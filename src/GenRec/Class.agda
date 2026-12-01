module GenRec.Class where

open import Haskell.Prelude

{-# FOREIGN AGDA2HS {-# LANGUAGE UndecidableInstances #-} #-}

private variable
  i : Type
  o : @0 i → Type

--------------------------------------------------------------------------------
-- DSL for recursive programs

record Recurse (i : Type) (o : @0 i → Type) (m : Type → Type) : Type₁ where
  field
    recurse : ∀ x → m (o x)

open Recurse ⦃ ... ⦄ public

{-# COMPILE AGDA2HS Recurse class #-}

record ApplicativeRec (i : Type) (o : @0 i → Type) (m : Type → Type) : Type₁ where
  field
    overlap ⦃ super₁ ⦄ : Applicative m
    overlap ⦃ super₂ ⦄ : Recurse i o m

open ApplicativeRec ⦃ ... ⦄ public

{-# COMPILE AGDA2HS ApplicativeRec class #-}

record MonadRec (i : Type) (o : @0 i → Type) (m : Type → Type) : Type₁ where
  field
    overlap ⦃ super₁ ⦄ : Monad m
    overlap ⦃ super₂ ⦄ : Recurse i o m

open MonadRec ⦃ ... ⦄ public

{-# COMPILE AGDA2HS MonadRec class #-}

instance
  iApplicativeRec : ⦃ _ : Applicative m ⦄ ⦃ _ : Recurse i o m ⦄ → ApplicativeRec i o m
  iApplicativeRec = record {}
  {-# COMPILE AGDA2HS iApplicativeRec #-}

  iMonadRec : ⦃ _ : Monad m ⦄ ⦃ _ : Recurse i o m ⦄ → MonadRec i o m
  iMonadRec = record {}
  {-# COMPILE AGDA2HS iMonadRec #-}


RecProg : (Type → Type) → (i : Type) → (@0 i → Type) → Type
RecProg m i o = (x : i) → m (o x)
{-# COMPILE AGDA2HS RecProg #-}

MonadRecProg : (i : Type) → (@0 i → Type) → Type₁
MonadRecProg i o = ∀ {m} ⦃ _ : MonadRec i o m ⦄ → RecProg m i o
syntax MonadRecProg i (λ x → o) = Π x ∈ i ↬ o
{-# COMPILE AGDA2HS MonadRecProg inline #-}

_↬_ : (i o : Type) → Type₁
i ↬ o = Π _ ∈ i ↬ o
{-# COMPILE AGDA2HS _↬_ inline #-}

ApplicativeRecProg : (i : Type) → (@0 i → Type) → Type₁
ApplicativeRecProg i o = ∀ {m} ⦃ _ : ApplicativeRec i o m ⦄ → RecProg m i o
syntax ApplicativeRecProg i (λ x → o) = Π x ∈ i ↬ᴬ o
{-# COMPILE AGDA2HS ApplicativeRecProg inline #-}

_↬ᴬ_ : (i o : Type) → Type₁
i ↬ᴬ o = Π _ ∈ i ↬ᴬ o
{-# COMPILE AGDA2HS _↬ᴬ_ inline #-}

infix 2 MonadRecProg _↬_ ApplicativeRecProg _↬ᴬ_
