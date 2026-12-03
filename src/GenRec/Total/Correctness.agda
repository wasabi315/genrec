module GenRec.Total.Correctness where

open import Haskell.Prelude
open import Haskell.Extra.Sigma
open import Haskell.Law.Equality using (subst; sym)
import Induction.WellFounded as WF

open import GenRec.Class
open import GenRec.Total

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

module @0 PartialCorrectness (prog : RecProg (Total i o) i o) (spec : Spec i o) where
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

--------------------------------------------------------------------------------
-- Total correctness

module @0 TotalCorrectness
  (prog : RecProg (Total i o) i o) (spec : Spec i o)
  {_≺_ : i → i → Type} (wf : WF.WellFounded _≺_)
  where
  open Acc (λ x → prog x .desc)
  open Spec spec

  Invariant : Type
  InvariantStep : ∀ x (desc : Desc i o (o x)) → Type

  Invariant = ∀ x → Pre x → InvariantStep x (prog x .desc)

  InvariantStep x (Ret y)    = Post x y
  InvariantStep x (Call y d) = y ≺ x × (Pre y × (∀ z → Post y z → InvariantStep x (d z)))

  module _ (inv : Invariant) where

    private
      Correct : i → Type
      Correct x = Σ[ rs ∈ Acc x ] Post x (result x rs)

      sound : ∀ x (rs : WF.Acc _≺_ x) → Pre x → Correct x

      soundStep : ∀ x (rs : WF.WfRec _≺_ (WF.Acc _≺_) x)
        → (desc : Desc i o (o x))
        → InvariantStep x desc
        → Σ[ rs ∈ AccStep desc ] Post x (resultStep desc rs)

      sound x (WF.acc rs) p =
        let rs , q = soundStep x rs (prog x .desc) (inv x p)
        in acc rs , q

      soundStep x rs (Ret _) h = tt , h
      soundStep x rs (Call y d) (y≺x , (p , hs)) =
        let rs₁ , q₁ = sound y (rs y≺x) p
            rs₂ , q₂ = soundStep x rs (d (result y rs₁)) (hs _ q₁)
        in (rs₁ , rs₂) , q₂

    runTotal-correct : ∀ x → Pre x → Σ[ rs ∈ Acc x ] Post x (runTotal prog x rs)
    runTotal-correct x p =
      let rs , q = sound x (wf x) p
      in rs , subst (Post x) (sym (runTotal-result prog x rs)) q
