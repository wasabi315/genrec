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

module Invariant (recDesc : ∀ x → Desc i o (o x)) (spec : Spec i o) where
  open Acc recDesc
  open Spec spec

  Invariant     : Type
  InvariantStep : (desc : Desc i o a) → (a → Type) → Type

  Invariant = ∀ x → Pre x → InvariantStep (recDesc x) (Post x)

  InvariantStep (Ret y)    Q = Q y
  InvariantStep (Call x d) Q = Pre x × (∀ y → Post x y → InvariantStep (d y) Q)

  module _ (inv : Invariant) where

    sound     : ∀ x (rs : Acc x) → Pre x → Post x (result x rs)
    soundStep : (desc : Desc i o a) (rs : AccStep desc) (Q : a → Type)
      → InvariantStep desc Q → Q (resultStep desc rs)

    sound x (acc rs) h = soundStep (recDesc x) rs (Post x) (inv x h)

    soundStep (Ret _) tt Q h = h
    soundStep (Call x d) (rs₁ , rs₂) Q (h , hs) =
      soundStep (d (result x rs₁)) rs₂ Q (hs _ (sound x rs₁ h))


module _ (prog : RecProg (Total i o) i o) (spec : Spec i o) where
  private
    open module @0 A = Acc (λ x → prog x .desc)
    open module @0 I = Invariant (λ x → prog x .desc) spec
  open Spec spec

  @0 runTotal-correct : Invariant
    → ∀ x (@0 rs : Acc x) → Pre x → Post x (runTotal prog x rs)
  runTotal-correct inv x rs p =
    subst (Post x) (sym (runTotal-result prog x rs)) (sound inv x rs p)

  @0 runTotalInline-correct : Invariant
    → ∀ x (@0 rs : Acc x) → Pre x → Post x (runTotalInline prog x rs)
  runTotalInline-correct inv x rs p =
    subst (Post x) (sym (runTotalInline-result prog x rs)) (sound inv x rs p)
