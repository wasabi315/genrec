module GenRec.OpenRec where

open import Haskell.Prelude
open import Haskell.Extra.Sigma
open import Haskell.Extra.Erase
open import Haskell.Extra.Refinement
open import Haskell.Law.Equality using (subst; cong; sym)

open import Induction.WellFounded

open import GenRec.Class
open import GenRec.Reflection
open import GenRec.Free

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
      → (∀ y → @0 Calls body y → ∃ _ (Graph (bodyOf y)))
      → ∃ _ (Graph body)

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

  bindOpenRec : OpenRec i o a → (a → OpenRec i o b) → OpenRec i o b
  bindOpenRec = λ m k → MkOpenRec (go m k)
    module BindOpenRec where
      go : (m : OpenRec i o a) (k : a → OpenRec i o b)
        → OpenRecInner (m .body >>= λ x → k x .body)
      go m k .run {bodyOf} self =
        let open Graph bodyOf
            x ⟨ p ⟩ = m .unOpenRec .run (λ y r → self y (left r))
            z ⟨ q ⟩ = k x .unOpenRec .run (λ y r → self y (right p r))
        in z ⟨ bind p q ⟩
  {-# COMPILE AGDA2HS bindOpenRec #-}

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
  iFunctorOpenRec     : Functor (OpenRec i o)
  iApplicativeOpenRec : Applicative (OpenRec i o)
  iMonadOpenRec       : Monad (OpenRec i o)

  iFunctorOpenRec     = record {DefaultFunctor (functorVia pureOpenRec bindOpenRec)}
  iApplicativeOpenRec = record {DefaultApplicative (applicativeVia pureOpenRec bindOpenRec)}
  iMonadOpenRec       = record {DefaultMonad (monadVia bindOpenRec)}

  iRecurseOpenRec : Recurse i o (OpenRec i o)
  iRecurseOpenRec .recurse = recurseOpenRec

  {-# COMPILE AGDA2HS iFunctorOpenRec     #-}
  {-# COMPILE AGDA2HS iApplicativeOpenRec #-}
  {-# COMPILE AGDA2HS iMonadOpenRec       #-}
  {-# COMPILE AGDA2HS iRecurseOpenRec     #-}

{-# DISPLAY MkOpenRec (PureOpenRec.go x)    = pure x    #-}
{-# DISPLAY MkOpenRec (BindOpenRec.go m k)  = m >>= k   #-}
{-# DISPLAY MkOpenRec (RecurseOpenRec.go x) = recurse x #-}

--------------------------------------------------------------------------------

module ByAcc (prog : RecProg (OpenRec i o) i o) where
  private open module G = Graph (λ x → prog x .body)
  open G public using (Graph; ε; _,_; Calls; here; there)

  -- evaluating at 'x' can make a recursive call at 'y'
  @0 _↜_ : i → i → Type
  y ↜ x = Calls (prog x .body) y

  -- run 'prog' at 'x', given 'x' is accessible under the call relation
  runOpenRec : ∀ x → @0 Acc _↜_ x → o x
  runOpenRec = λ x rs → go x rs .value
    module RunOpenRec where
      go : ∀ x → @0 Acc _↜_ x → ∃ _ (Graph (prog x .body))
      go x (acc rs) = prog x .unOpenRec .run λ y p → go y (rs p)

  {-# COMPILE AGDA2HS runOpenRec #-}
  {-# FOREIGN AGDA2HS {-# INLINE runOpenRec #-} #-}

  @0 runOpenRec-sound : ∀ {x} (rs : Acc _↜_ x) → Graph (prog x .body) (runOpenRec x rs)
  runOpenRec-sound rs = RunOpenRec.go _ rs .proof

  @0 runOpenRec-unfold : ∀ (wf : WellFounded _↜_) x →
    runOpenRec x (wf x) ≡ evalFree (λ x → runOpenRec x (wf x)) (prog x .body)
  runOpenRec-unfold wf x =
    deterministic (runOpenRec-sound (wf x)) (go (prog x .body))
    where
      go : (m : Free i o a) → Graph m (evalFree (λ y → runOpenRec y (wf y)) m)
      go (Pure _) = ε
      go (Call y k) = runOpenRec-sound (wf y) , go (k (runOpenRec y (wf y)))

--------------------------------------------------------------------------------

module ByDom (prog : RecProg (OpenRec i o) i o) where
  open Dom (λ x → prog x .body) public
  private open module M = ByAcc prog hiding (runOpenRec; runOpenRec-unfold)

  graph-result : ∀ {x} (rs : Dom x) {v} → Graph (prog x .body) v → result _ rs ≡ v
  graph-resultStep : ∀ (m : Free i o a) (rs : DomStep m) {v} → Graph m v → resultStep m rs ≡ v

  graph-result (dom rs) p = graph-resultStep (prog _ .body) rs p

  graph-resultStep (Pure _) tt ε = refl
  graph-resultStep (Call x k) (rs₁ , rs₂) (p , q)
    rewrite graph-result rs₁ p
    = graph-resultStep (k _) rs₂ q

  toAcc : ∀ {x} → Dom x → Acc _↜_ x
  toAccStep : (m : Free i o a) → DomStep m → (∀ {y} → Calls m y → Acc _↜_ y)

  toAcc (dom rs) = acc (toAccStep (prog _ .body) rs)

  toAccStep (Call y k) (rs₁ , rs₂) here = toAcc rs₁
  toAccStep (Call y k) (dom rs , ks) (there p q)
    rewrite graph-resultStep (prog y .body) rs p
    = toAccStep (k _) ks q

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
