module GenRec.OpenRec.Applicative where

open import Haskell.Prelude
open import Haskell.Extra.Sigma
open import Haskell.Extra.Erase
open import Haskell.Extra.Refinement
open import Haskell.Law.Equality using (cong; sym)

open import Induction.WellFounded

open import GenRec.Class
open import GenRec.Free.Applicative

private
  variable
    i : Type
    o : @0 i → Type

--------------------------------------------------------------------------------

-- for better display and preventing excessive unfolding
-- co-pattern-matching is allowed for unboxed records in agda2hs
private record OpenRecInner (@0 body : Free i o a) : Type where
  no-eta-equality
  field
    run : ∀ {@0 bodyOf} (let open Graph bodyOf)
      → (∀ y → @0 (body ↝ y) → ∃ _ (bodyOf y ⇓_))
      → ∃ _ (body ⇓_)

record OpenRec (i : Type) (o : @0 i → Type) (a : Type) : Type where
  no-eta-equality
  constructor MkOpenRec
  field
    @0 {body} : Free i o a
    unOpenRec : OpenRecInner body

open OpenRecInner
open OpenRec public
{-# COMPILE AGDA2HS OpenRecInner unboxed #-}
{-# COMPILE AGDA2HS OpenRec      newtype #-}

private
  pureOpenRec : a → OpenRec i o a
  pureOpenRec = λ x → MkOpenRec (go x)
    module PureOpenRec where
      go : (x : a) → OpenRecInner {i} {o} (pure x)
      go x .run _ = x ⟨ Graph.ε ⟩
  {-# COMPILE AGDA2HS pureOpenRec #-}

  fmapOpenRec : (a → b) → OpenRec i o a → OpenRec i o b
  fmapOpenRec = λ f m → MkOpenRec (go f m)
    module FmapOpenRec where
      go : (f : a → b) (m : OpenRec i o a) → OpenRecInner (f <$> m .body)
      go f m .run {bodyOf} self =
        let open Graph bodyOf
            x ⟨ p ⟩ = m .unOpenRec .run λ y r → self y (fmap↝ r)
        in f x ⟨ fmap⇓ p ⟩
  {-# COMPILE AGDA2HS fmapOpenRec #-}

  liftA2OpenRec : (a → b → c) → OpenRec i o a → OpenRec i o b → OpenRec i o c
  liftA2OpenRec = λ f m n → MkOpenRec (go f m n)
    module LiftA2OpenRec where
      go : (f : a → b → c) (m : OpenRec i o a) (n : OpenRec i o b)
        → OpenRecInner (liftA2 f (m .body) (n .body))
      go f m n .run {bodyOf} self =
        let open Graph bodyOf
            x ⟨ p ⟩ = m .unOpenRec .run λ y r → self y (liftA2ˡ r)
            z ⟨ q ⟩ = n .unOpenRec .run λ y r → self y (liftA2ʳ (m .body) r)
        in f x z ⟨ liftA2⇓ p q ⟩
  {-# COMPILE AGDA2HS liftA2OpenRec #-}

  recurseOpenRec : (x : i) → OpenRec i o (o x)
  recurseOpenRec = λ x → MkOpenRec (go x)
    module RecurseOpenRec where
      go : (x : i) → OpenRecInner {i} {o} (recurse x)
      go x .run {bodyOf} self =
        let open Graph bodyOf
            z ⟨ p ⟩ = self x here
        in z ⟨ p , ε ⟩
  {-# COMPILE AGDA2HS recurseOpenRec #-}

instance
  iDefaultFunctorOpenRec : DefaultFunctor (OpenRec i o)
  iDefaultFunctorOpenRec .DefaultFunctor.fmap = fmapOpenRec

  iFunctorOpenRec : Functor (OpenRec i o)
  iFunctorOpenRec = record {DefaultFunctor iDefaultFunctorOpenRec}
  {-# COMPILE AGDA2HS iFunctorOpenRec #-}

  iApplicativeFromLiftA2OpenRec : ApplicativeFromLiftA2 (OpenRec i o)
  iApplicativeFromLiftA2OpenRec .ApplicativeFromLiftA2.pure = pureOpenRec
  iApplicativeFromLiftA2OpenRec .ApplicativeFromLiftA2.liftA2 = liftA2OpenRec

  iApplicativeOpenRec : Applicative (OpenRec i o)
  iApplicativeOpenRec = record {ApplicativeFromLiftA2 iApplicativeFromLiftA2OpenRec}
  {-# COMPILE AGDA2HS iApplicativeOpenRec #-}

  iRecurseOpenRec : Recurse i o (OpenRec i o)
  iRecurseOpenRec .recurse = recurseOpenRec
  {-# COMPILE AGDA2HS iRecurseOpenRec #-}

{-# DISPLAY MkOpenRec (PureOpenRec.go x)       = pure x       #-}
{-# DISPLAY MkOpenRec (FmapOpenRec.go f m)     = fmap f m     #-}
{-# DISPLAY MkOpenRec (LiftA2OpenRec.go f m n) = liftA2 f m n #-}
{-# DISPLAY MkOpenRec (RecurseOpenRec.go x)    = recurse x    #-}

--------------------------------------------------------------------------------

module ByAcc (prog : RecProg (OpenRec i o) i o) where
  private open module G = Graph (λ x → prog x .body)
  open G public using (Graph; _⇓_; ε; _,_; Calls; _↝_; here; there; _↜_)

  -- run 'prog' at 'x', given 'x' is accessible under the call relation
  runOpenRec : ∀ x → @0 Acc _↜_ x → o x
  runOpenRec = λ x rs → go x rs .value
    module RunOpenRec where
      go : ∀ x → @0 Acc _↜_ x → ∃ _ (prog x .body ⇓_)
      go x (acc rs) = prog x .unOpenRec .run λ y p → go y (rs p)
  {-# COMPILE AGDA2HS runOpenRec #-}
  {-# FOREIGN AGDA2HS {-# INLINE runOpenRec #-} #-}

  @0 runOpenRec-sound : ∀ {x} (rs : Acc _↜_ x) → prog x .body ⇓ runOpenRec x rs
  runOpenRec-sound rs = RunOpenRec.go _ rs .proof

  @0 runOpenRec-unfold : ∀ (wf : WellFounded _↜_) x →
    runOpenRec x (wf x) ≡ evalFree (λ x → runOpenRec x (wf x)) (prog x .body)
  runOpenRec-unfold wf x =
    deterministic (runOpenRec-sound (wf x)) (go (prog x .body))
    where
      go : (m : Free i o a) → m ⇓ evalFree (λ y → runOpenRec y (wf y)) m
      go (Pure x)   = ε
      go (Call x m) = runOpenRec-sound (wf x) , go m

--------------------------------------------------------------------------------

module ByDom (prog : RecProg (OpenRec i o) i o) where
  open Dom (λ x → prog x .body) public
  private open module M = ByAcc prog hiding (runOpenRec; runOpenRec-unfold)
  open DomToAcc (λ x → prog x .body)

  runOpenRec : ∀ x → @0 Dom x → o x
  runOpenRec x rs = M.runOpenRec x (toAcc rs)
  {-# COMPILE AGDA2HS runOpenRec inline #-}

  @0 runOpenRec-result : ∀ {x} (rs : Dom x) → runOpenRec x rs ≡ result x rs
  runOpenRec-result rs = sym (graph-result rs (runOpenRec-sound (toAcc rs)))

  @0 runOpenRec-irr-Dom : ∀ {x} (rs rs′ : Dom x) → runOpenRec x rs ≡ runOpenRec x rs′
  runOpenRec-irr-Dom rs rs′ = cong (λ rs → runOpenRec _ rs) (isPropDom rs rs′)

  @0 runOpenRec-unfold : ∀ (all : ∀ x → Dom x) x →
    runOpenRec x (all x) ≡ evalFree (λ x → runOpenRec x (all x)) (prog x .body)
  runOpenRec-unfold all = M.runOpenRec-unfold λ x → toAcc (all x)
