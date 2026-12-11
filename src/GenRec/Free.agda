module GenRec.Free where

open import Haskell.Prelude
open import Haskell.Extra.Refinement
open import Haskell.Extra.Sigma
open import Haskell.Law.Equality

open import Induction.WellFounded

open import GenRec.Class
open import GenRec.DeriveMonad

private
  variable
    i : Type
    o : @0 i → Type

--------------------------------------------------------------------------------

data Free (i : Type) (o : @0 i → Type) (a : Type) : Type where
  Pure : a → Free i o a
  Call : ∀ x → (o x → Free i o a) → Free i o a

evalFree : (∀ x → o x) → Free i o a → a
evalFree self (Pure y)   = y
evalFree self (Call x k) = evalFree self (k (self x))

private
  pureFree : a → Free i o a
  pureFree = Pure

  bindFree : Free i o a → (a → Free i o b) → Free i o b
  bindFree (Pure a)   k = k a
  bindFree (Call x j) k = Call x λ o → bindFree (j o) k

unquoteDecl iFunctorFree iApplicativeFree iMonadFree =
  deriveMonad iFunctorFree iApplicativeFree iMonadFree
    (quote pureFree) (quote bindFree)

instance
  iRecurseFree : Recurse i o (Free i o)
  iRecurseFree .recurse x = Call x Pure

{-# DISPLAY Pure x       = pure x          #-}
{-# DISPLAY bindFree m k = m >>= k         #-}
{-# DISPLAY Call x k     = recurse x >>= k #-}
{-# DISPLAY Call x Pure  = recurse x       #-}

--------------------------------------------------------------------------------

module @0 Graph (@0 bodyOf : ∀ x → Free i o (o x)) where
  infix 4 _⇓_ _↝_ _↜_

  -- 'm' evaluates to 'v'
  data Graph {a : Type} : Free i o a → a → Type
  _⇓_ = Graph
  data Graph where
    ε   : ∀ {v} → (Pure v ⇓ v)
    _,_ : ∀ {x k v w} → (bodyOf x ⇓ v) → (k v ⇓ w) → (Call x k ⇓ w)

  _▷_ : ∀ {m k} {v : a} {w : b} → (m ⇓ v) → (k v ⇓ w) → ((m >>= k) ⇓ w)
  ε       ▷ r = r
  (p , q) ▷ r = p , (q ▷ r)

  deterministic : ∀ {m} {v w : a} → (m ⇓ v) → (m ⇓ w) → v ≡ w
  deterministic ε ε = refl
  deterministic (p , q) (p′ , q′) rewrite deterministic p p′ = deterministic q q′

  -- 'm' makes a call at 'x'
  data Calls {a : Type} : Free i o a → i → Type
  _↝_ = Calls
  data Calls where
    here  : ∀ {x k} → (Call x k ↝ x)
    there : ∀ {x k v y} → (bodyOf x ⇓ v) → (k v ↝ y) → (Call x k ↝ y)

  -- evaluating at 'x' can make a call at 'y'
  _↜_ : i → i → Type
  y ↜ x = bodyOf x ↝ y

  left : ∀ {m : Free i o a} {k : a → Free i o b} {x}
    → (m ↝ x) → ((m >>= k) ↝ x)
  left here        = here
  left (there p q) = there p (left q)

  right : ∀ {m : Free i o a} {k : a → Free i o b} {x v}
    → (m ⇓ v) → (k v ↝ x) → ((m >>= k) ↝ x)
  right ε       r = r
  right (p , q) r = there p (right q r)

--------------------------------------------------------------------------------
-- Inductive-recursive Bove-Capretta predicate

module @0 Dom (@0 bodyOf : ∀ x → Free i o (o x)) where

  data Dom (x : i) : Type
  DomStep : (body : Free i o a) → Type

  result     : ∀ x → Dom x → o x
  resultStep : (body : Free i o a) → DomStep body → a

  data Dom x where
    dom : DomStep (bodyOf x) → Dom x

  DomStep (Pure _)   = ⊤
  DomStep (Call x k) = Σ[ rs ∈ Dom x ] DomStep (k (result x rs))

  result x (dom rs) = resultStep (bodyOf x) rs

  resultStep (Pure y)   tt          = y
  resultStep (Call x k) (rs₁ , rs₂) = resultStep (k (result x rs₁)) rs₂

  -- Dom is a proposition

  isPropDom     : ∀ {x} (rs rs′ : Dom x) → rs ≡ rs′
  isPropDomStep : ∀ m (rs rs′ : DomStep {a} m) → rs ≡ rs′

  isPropDom (dom rs) (dom rs′) = cong dom (isPropDomStep (bodyOf _) rs rs′)

  isPropDomStep (Pure x) tt tt = refl
  isPropDomStep (Call x k) (rs₁ , rs₂) (rs₁′ , rs₂′)
    rewrite isPropDom rs₁ rs₁′ | isPropDomStep (k _) rs₂ rs₂′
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

  graph-resultStep (Pure _) tt ε = refl
  graph-resultStep (Call x k) (rs₁ , rs₂) (p , q)
    rewrite graph-result rs₁ p
    = graph-resultStep (k _) rs₂ q

  toAcc     : ∀ {x} → Dom x → Acc _↜_ x
  toAccStep : ∀ m → DomStep {a} m → (∀ {y} → (m ↝ y) → Acc _↜_ y)

  toAcc (dom rs) = acc (toAccStep (bodyOf _) rs)

  toAccStep (Call y k) (rs₁ , rs₂) here = toAcc rs₁
  toAccStep (Call y k) (rs₁ , rs₂) (there p q)
    rewrite graph-result rs₁ p
    = toAccStep (k _) rs₂ q
