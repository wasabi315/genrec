module GenRec.Free.Applicative where

open import Haskell.Prelude
open import Haskell.Extra.Refinement
open import Haskell.Extra.Sigma
open import Haskell.Law.Equality

open import Induction.WellFounded

open import GenRec.Class

private
  variable
    i : Type
    o : @0 i → Type

--------------------------------------------------------------------------------

-- FunList!
data Free (i : Type) (o : @0 i → Type) (a : Type) : Type where
  Pure : a → Free i o a
  Call : ∀ x → Free i o (o x → a) → Free i o a

evalFree : (∀ x → o x) → Free i o a → a
evalFree self (Pure y)   = y
evalFree self (Call x m) = evalFree self m (self x)

fmapFree : (a → b) → Free i o a → Free i o b
fmapFree f (Pure x)   = Pure (f x)
fmapFree f (Call x m) = Call x (fmapFree (f ∘_) m)

liftA2Free : (a → b → c) → Free i o a → Free i o b → Free i o c
liftA2Free f (Pure x)   n = fmapFree (f x) n
liftA2Free f (Call x m) n = Call x (liftA2Free (λ g z w → f (g w) z) m n)

instance
  iDefaultFunctorFree : DefaultFunctor (Free i o)
  iDefaultFunctorFree .DefaultFunctor.fmap = fmapFree

  iFunctorFree : Functor (Free i o)
  iFunctorFree = record {DefaultFunctor iDefaultFunctorFree}

  iApplicativeFromLiftA2Free : ApplicativeFromLiftA2 (Free i o)
  iApplicativeFromLiftA2Free .ApplicativeFromLiftA2.pure = Pure
  iApplicativeFromLiftA2Free .ApplicativeFromLiftA2.liftA2 = liftA2Free

  iApplicativeFree : Applicative (Free i o)
  iApplicativeFree = record {ApplicativeFromLiftA2 iApplicativeFromLiftA2Free}

  iRecurseFree : Recurse i o (Free i o)
  iRecurseFree .recurse x = Call x (Pure id)

--------------------------------------------------------------------------------

module @0 Graph (@0 bodyOf : ∀ x → Free i o (o x)) where
  infix 4 _⇓_ _↝_ _↜_

  -- 'm' evaluates to 'v'
  data Graph {a : Type} : Free i o a → a → Type
  _⇓_ = Graph
  data Graph where
    ε   : ∀ {v} → (Pure v ⇓ v)
    _,_ : ∀ {x m v f} → (bodyOf x ⇓ v) → (m ⇓ f) → (Call x m ⇓ f v)

  fmap⇓ : ∀ {f : a → b} {m v} → (m ⇓ v) → (fmap f m ⇓ f v)
  fmap⇓ ε       = ε
  fmap⇓ (p , q) = p , fmap⇓ q

  liftA2⇓ : ∀ {m n v w} {f : a → b → c} → (m ⇓ v) → (n ⇓ w) → (liftA2 f m n ⇓ f v w)
  liftA2⇓ ε       r = fmap⇓ r
  liftA2⇓ (p , q) r = p , liftA2⇓ q r

  deterministic : ∀ {m} {v w : a} → (m ⇓ v) → (m ⇓ w) → v ≡ w
  deterministic ε ε = refl
  deterministic (p , q) (p′ , q′)
    rewrite deterministic p p′ | deterministic q q′ = refl

  -- 'm' makes a call at 'x'
  data Calls {a : Type} : Free i o a → i → Type
  _↝_ = Calls
  data Calls where
    here  : ∀ {x m} → (Call x m ↝ x)
    there : ∀ {x y m} → (m ↝ x) → (Call y m ↝ x)

  -- evaluating at 'x' can make a call at 'y'
  _↜_ : i → i → Type
  y ↜ x = bodyOf x ↝ y

  fmap↝ : ∀ {f : a → b} {m y} → (m ↝ y) → (fmap f m ↝ y)
  fmap↝ here      = here
  fmap↝ (there r) = there (fmap↝ r)

  liftA2ˡ : ∀ {f : a → b → c} {m n y} → (m ↝ y) → (liftA2 f m n ↝ y)
  liftA2ˡ here      = here
  liftA2ˡ (there r) = there (liftA2ˡ r)

  liftA2ʳ : ∀ {f : a → b → c} m {n y} → (n ↝ y) → (liftA2 f m n ↝ y)
  liftA2ʳ (Pure _)   r = fmap↝ r
  liftA2ʳ (Call _ m) r = there (liftA2ʳ m r)

--------------------------------------------------------------------------------
-- Bove-Capretta predicate

module @0 Dom (@0 bodyOf : ∀ x → Free i o (o x)) where

  data Dom (x : i) : Type
  DomStep : (body : Free i o a) → Type

  data Dom x where
    dom : DomStep (bodyOf x) → Dom x

  DomStep (Pure x)   = ⊤
  DomStep (Call x m) = Dom x × DomStep m

  result     : ∀ x → Dom x → o x
  resultStep : (body : Free i o a) → DomStep body → a

  result x (dom rs) = resultStep (bodyOf x) rs

  resultStep (Pure y)   tt          = y
  resultStep (Call x m) (rs₁ , rs₂) = resultStep m rs₂ (result x rs₁)

  -- Dom is a proposition

  isPropDom     : ∀ {x} (rs rs′ : Dom x) → rs ≡ rs′
  isPropDomStep : ∀ m (rs rs′ : DomStep {a} m) → rs ≡ rs′

  isPropDom (dom rs) (dom rs′) = cong dom (isPropDomStep (bodyOf _) rs rs′)

  isPropDomStep (Pure x) tt tt = refl
  isPropDomStep (Call x m) (rs₁ , rs₂) (rs₁′ , rs₂′)
    rewrite isPropDom rs₁ rs₁′ | isPropDomStep m rs₂ rs₂′
    = refl

  result-irr-Dom : ∀ {x} (rs rs′ : Dom x) → result x rs ≡ result x rs′
  result-irr-Dom rs rs′ rewrite isPropDom rs rs′ = refl

--------------------------------------------------------------------------------

module @0 DomToAcc (@0 bodyOf : ∀ x → Free i o (o x)) where
  open Graph bodyOf
  open Dom bodyOf

  graph-result     : ∀ {x} (rs : Dom x) {v} → (bodyOf x ⇓ v) → result x rs ≡ v
  graph-resultStep : ∀ m (rs : DomStep {a} m) {v} → (m ⇓ v) → resultStep m rs ≡ v

  graph-result (dom rs) p = graph-resultStep (bodyOf _) rs p

  graph-resultStep (Pure x) tt ε = refl
  graph-resultStep (Call x m) (rs₁ , rs₂) (p , q)
    rewrite graph-result rs₁ p | graph-resultStep m rs₂ q
    = refl

  toAcc     : ∀ {x} → Dom x → Acc _↜_ x
  toAccStep : ∀ m → DomStep {a} m → (∀ {y} → (m ↝ y) → Acc _↜_ y)

  toAcc (dom rs) = acc (toAccStep (bodyOf _) rs)

  toAccStep (Call x m) (rs₁ , rs₂) here      = toAcc rs₁
  toAccStep (Call x m) (rs₁ , rs₂) (there p) = toAccStep m rs₂ p
