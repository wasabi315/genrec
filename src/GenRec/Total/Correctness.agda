module GenRec.Total.Correctness where

open import Haskell.Prelude
open import Haskell.Extra.Sigma
open import Haskell.Law.Equality using (subst; sym)

open import GenRec.Class
open import GenRec.Total

private variable
  i : Type
  o : @0 i → Type

--------------------------------------------------------------------------------
-- Partial correctness
-- Ref: Wouter Swierstra and Tim Baanen,
--      A predicate transformer semantics for effects (ICFP 2019)

record Spec (i : Type) (o : @0 i → Type) : Type₁ where
  field
    Pre  : i → Type
    Post : (x : i) → o x → Type

module @0 Correctness (prog : RecProg (Total i o) i o) (spec : Spec i o) where
  open Acc (λ x → prog x .desc)
  open Spec spec

  Invariant : Type
  InvariantStep : ∀ x (desc : Desc i o (o x)) → Type

  Invariant = ∀ x → Pre x → InvariantStep x (prog x .desc)

  InvariantStep x (Ret y)    = Post x y
  InvariantStep x (Call y d) = Pre y × (∀ z → Post y z → InvariantStep x (d z))

  module _ (inv : Invariant) where

    private
      sound     : ∀ x (rs : Acc x) → Pre x → Post x (result x rs)
      soundStep : ∀ x (desc : Desc i o (o x)) (rs : AccStep desc)
        → InvariantStep x desc → Post x (resultStep desc rs)

      sound x (acc rs) h = soundStep x (prog x .desc) rs (inv x h)

      soundStep x (Ret _) tt h = h
      soundStep x (Call y d) (rs₁ , rs₂) (h , hs) =
        soundStep x (d (result y rs₁)) rs₂ (hs _ (sound y rs₁ h))

    runTotal-correct : ∀ x (@0 rs : Acc x) → Pre x → Post x (runTotal prog x rs)
    runTotal-correct x rs p =
      subst (Post x) (sym (runTotal-result prog x rs)) (sound x rs p)
