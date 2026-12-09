module GenRec.DepthBound.Correctness where

open import Haskell.Prelude hiding (All)
open import Haskell.Extra.Dec
open import Haskell.Extra.Nat
open import Haskell.Extra.Refinement
open import Haskell.Law.Eq

open import GenRec.Class
open import GenRec.DepthBound
open import GenRec.OpenRec.Correctness using (Spec) public

private variable
  i : Type
  o : @0 i → Type

--------------------------------------------------------------------------------

module Correctness (prog : RecProg (DepthBound i o) i o) (spec : Spec i o) where
  open Spec spec

  Correct : (∀ x → Maybe (o x)) → Type
  Correct prog = ∀ x {y} → Pre x → prog x ≡ Just y → Post x y

  Invariant : Type
  Invariant = ∀ {self} (ih : Correct self) → Correct (λ x → prog x .unDepthBound self)

  runDepthBound-correct : Invariant → ∀ d → Correct (runDepthBound prog d)
  runDepthBound-correct inv = λ d → go (suc d)
    where
      go : ∀ d → Correct (RunDepthBound.go prog d)
      go (suc d) x h
        with d ⟨ refl ⟩ ← predNat (suc d) (isEquality (suc d) 0)
        = inv (go d) x h
