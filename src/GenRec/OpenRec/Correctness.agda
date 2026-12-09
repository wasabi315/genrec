module GenRec.OpenRec.Correctness where

open import Haskell.Prelude
open import Haskell.Extra.Sigma
open import Induction.WellFounded

open import GenRec.Class
open import GenRec.Free
open import GenRec.OpenRec

private variable
  i : Type
  o : @0 i → Type

-- Ref: Wouter Swierstra and Tim Baanen,
--      A predicate transformer semantics for effects (ICFP 2019)

--------------------------------------------------------------------------------

record Spec (i : Type) (o : @0 i → Type) : Type₁ where
  field
    Pre  : i → Type
    Post : (x : i) → o x → Type

--------------------------------------------------------------------------------
-- Partial correctness

module @0 PartialCorrectness (prog : RecProg (OpenRec i o) i o) (spec : Spec i o) where
  open ByAcc prog
  open Spec spec

  Invariant : Type
  InvariantStep : ∀ x (body : Free i o (o x)) → Type

  Invariant = ∀ x → Pre x → InvariantStep x (prog x .body)

  InvariantStep x (Pure y)   = Post x y
  InvariantStep x (Call y d) = Pre y × (∀ z → Post y z → InvariantStep x (d z))

  module _ (inv : Invariant) where

    sound : ∀ x {v} → Graph (prog x .body) v → Pre x → Post x v
    soundStep : ∀ x (m : Free i o (o x)) {v} → Graph m v → InvariantStep x m → Post x v

    sound x p h = soundStep x (prog x .body) p (inv x h)

    soundStep x (Pure _) ε h = h
    soundStep x (Call y k) (p , q) (h , hs) =
      soundStep x (k _) q (hs _ (sound y p h))

    runOpenRec-correct : ∀ x (rs : Acc _↜_ x) → Pre x → Post x (runOpenRec x rs)
    runOpenRec-correct x rs = sound x (runOpenRec-sound rs)

--------------------------------------------------------------------------------
-- Total correctness

module @0 TotalCorrectness
  (prog : RecProg (OpenRec i o) i o) (spec : Spec i o)
  {_≺_ : i → i → Type} (wf : WellFounded _≺_)
  where
  open ByAcc prog
  open Spec spec
  private module P = PartialCorrectness prog spec

  Invariant : Type
  InvariantStep : ∀ x (body : Free i o (o x)) → Type

  Invariant = ∀ x → Pre x → InvariantStep x (prog x .body)

  InvariantStep x (Pure y)   = Post x y
  InvariantStep x (Call y d) = y ≺ x × (Pre y × (∀ z → Post y z → InvariantStep x (d z)))

  module _ (inv : Invariant) where

    private
      weaken : ∀ x (m : Free i o (o x)) → InvariantStep x m → P.InvariantStep x m
      weaken x (Pure _)   h              = h
      weaken x (Call y k) (_ , (p , hs)) = p , λ z q → weaken x (k z) (hs z q)

      pinv : P.Invariant
      pinv x p = weaken x (prog x .body) (inv x p)

      term : ∀ x → Acc _≺_ x → Pre x → Acc _↜_ x
      termStep : ∀ x → WfRec _≺_ (Acc _≺_) x
        → (m : Free i o (o x)) → InvariantStep x m
        → ∀ {y} → Calls m y → Acc _↜_ y

      term x (acc rs) p = acc (termStep x rs (prog x .body) (inv x p))

      termStep x rs (Call y k) (h , (p , _)) here = term y (rs h) p
      termStep x rs (Call y k) (_ , (p , hs)) (there q r) =
        termStep x rs (k _) (hs _ (P.sound pinv y q p)) r

    runOpenRec-correct : ∀ x → Pre x → Σ[ rs ∈ Acc _↜_ x ] Post x (runOpenRec x rs)
    runOpenRec-correct x p =
      let rs = term x (wf x) p
      in rs , P.runOpenRec-correct pinv x rs p
