module GenRec.Free where

open import Haskell.Prelude
open import Haskell.Extra.Refinement
open import Haskell.Extra.Sigma
open import Haskell.Law.Equality

open import GenRec.Class
open import GenRec.Reflection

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


instance
  iFunctorFree     : Functor (Free i o)
  iApplicativeFree : Applicative (Free i o)
  iMonadFree       : Monad (Free i o)

  iFunctorFree     = record {DefaultFunctor (functorVia pureFree bindFree)}
  iApplicativeFree = record {DefaultApplicative (applicativeVia pureFree bindFree)}
  iMonadFree       = record {DefaultMonad (monadVia bindFree)}

  iRecurseFree : Recurse i o (Free i o)
  iRecurseFree .recurse x = Call x Pure

{-# DISPLAY Pure x       = pure x          #-}
{-# DISPLAY bindFree m k = m >>= k         #-}
{-# DISPLAY Call x k     = recurse x >>= k #-}
{-# DISPLAY Call x Pure  = recurse x       #-}

--------------------------------------------------------------------------------

module @0 Graph (@0 bodyOf : ∀ x → Free i o (o x)) where

  data Graph {a : Type} : Free i o a → a → Type where
    ε   : ∀ {v} → Graph (Pure v) v
    _,_ : ∀ {x k v w} → Graph (bodyOf x) v → Graph (k v) w → Graph (Call x k) w

  bind : ∀ {m : Free i o a} {k : a → Free i o b} {v w}
    → Graph m v → Graph (k v) w → Graph (m >>= k) w
  bind ε       r = r
  bind (p , q) r = p , bind q r

  deterministic : ∀ {m : Free i o a} {v w} → Graph m v → Graph m w → v ≡ w
  deterministic ε ε = refl
  deterministic (p , q) (p′ , q′) rewrite deterministic p p′ = deterministic q q′

  -- 'm' makes a call at 'x'
  data Calls {a : Type} : (m : Free i o a) (x : i) → Type where
    here  : ∀ {x k} → Calls (Call x k) x
    there : ∀ {x k v y} → Graph (bodyOf x) v → Calls (k v) y → Calls (Call x k) y

  left : ∀ {m : Free i o a} {k : a → Free i o b} {x}
    → Calls m x → Calls (m >>= k) x
  left here        = here
  left (there p q) = there p (left q)

  right : ∀ {m : Free i o a} {k : a → Free i o b} {x v}
    → Graph m v → Calls (k v) x → Calls (m >>= k) x
  right ε       r = r
  right (p , q) r = there p (right q r)

--------------------------------------------------------------------------------
-- Bove-Capretta predicate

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
  isPropDomStep : (m : Free i o a) (rs rs′ : DomStep m) → rs ≡ rs′

  isPropDom {x} (dom rs) (dom rs′) = cong dom (isPropDomStep (bodyOf x) rs rs′)

  isPropDomStep (Pure x) tt tt = refl
  isPropDomStep (Call x k) (rs₁ , rs₂) (rs₁′ , rs₂′)
    rewrite isPropDom rs₁ rs₁′ | isPropDomStep (k _) rs₂ rs₂′
    = refl

  result-irr-Dom : ∀ {x} (rs rs′ : Dom x) → result x rs ≡ result x rs′
  result-irr-Dom rs rs′ rewrite isPropDom rs rs′ = refl
