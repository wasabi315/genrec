module GenRec.DepthBound where

open import Haskell.Prelude
open import Haskell.Extra.Dec
open import Haskell.Extra.Nat
open import Haskell.Extra.Refinement
open import Haskell.Law.Eq

open import GenRec.Class
open import GenRec.DeriveMonad

private variable
  i : Type
  o : @0 i → Type

--------------------------------------------------------------------------------

record DepthBound (i : Type) (o : @0 i → Type) (a : Type) : Type where
  no-eta-equality
  field
    unDepthBound : (∀ x → Maybe (o x)) → Maybe a

open DepthBound public
{-# COMPILE AGDA2HS DepthBound newtype #-}

module _ (prog : RecProg (DepthBound i o) i o) where

  runDepthBound : Nat → ∀ x → Maybe (o x)
  runDepthBound = λ d → go (suc d)
    module RunDepthBound where mutual
      go : Nat → ∀ x → Maybe (o x)
      go d x = ifDec (d ≟ 0) Nothing λ ⦃ d≠0 ⦄ → step x (predNat d d≠0)

      step : ∀ {@0 d} x → ∃ Nat (λ d′ → d ≡ suc d′) → Maybe (o x)
      step x (d ⟨ refl ⟩) = prog x .unDepthBound (go d)
  {-# COMPILE AGDA2HS runDepthBound #-}
  {-# FOREIGN AGDA2HS {-# INLINE runDepthBound #-} #-}


private
  pureDB : a → DepthBound i o a
  pureDB x = record { unDepthBound = λ _ → Just x }
  {-# COMPILE AGDA2HS pureDB #-}

  bindDB : DepthBound i o a → (a → DepthBound i o b) → DepthBound i o b
  bindDB m k = record
    { unDepthBound = λ self → m .unDepthBound self >>= λ x → k x .unDepthBound self }
  {-# COMPILE AGDA2HS bindDB #-}

unquoteDecl iFunctorDepthBound iApplicativeDepthBound iMonadDepthBound =
  deriveMonadHs iFunctorDepthBound iApplicativeDepthBound iMonadDepthBound
    (quote pureDB) (quote bindDB)

instance
  iRecurseDepthBound : Recurse i o (DepthBound i o)
  iRecurseDepthBound .recurse x = record { unDepthBound = λ self → self x }
  {-# COMPILE AGDA2HS iRecurseDepthBound #-}
