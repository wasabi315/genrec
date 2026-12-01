module GenRec.Size where

open import Haskell.Prelude

--------------------------------------------------------------------------------
-- Nat-based sizes
-- --sized-types is infective, and I don't want to require downstream
-- modules to enable the unsound flag.
-- Ref: https://blog.ielliott.io/sized-types-and-coinduction-in-safe-agda

Size = Nat

record ■ (a : @0 Size → Type) (@0 s : Size) : Type where
  constructor delay
  field
    force : ∀ {@0 t} ⦃ @0 _ : s ≡ suc t ⦄ → a t

open ■ public

{-# COMPILE AGDA2HS ■ unboxed #-}
