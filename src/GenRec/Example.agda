{-# OPTIONS --rewriting #-}

module GenRec.Example where

open import Haskell.Prelude hiding (_<_; All; _,_,_) renaming (_,_ to infixr 4 _,_)
open import Haskell.Law.Equality using (cong)
open import Haskell.Extra.Refinement
open import Haskell.Extra.Sigma renaming (_,_ to infixr 4 _,_)

open import GenRec

--------------------------------------------------------------------------------
-- Example: Naive Fibonacci

module Fib where
  open import Haskell.Law.Eq
  open import Haskell.Law.Equality
  open import Haskell.Law.Maybe
  open import Haskell.Extra.Dec
  open import Haskell.Extra.Nat
  open import Agda.Builtin.Equality.Rewrite
  open import Data.Nat.Base using (2+)

  opaque
    caseNat : Nat → a → (Nat → a) → a
    caseNat n z s =
      ifDec (n ≟ 0) z λ ⦃ n≠0 ⦄ →
      case predNat n n≠0 of λ where
        (n ⟨⟩) → s n
    {-# COMPILE AGDA2HS caseNat inline #-}

    caseNatZero : (z : a) (s : Nat → a) → caseNat 0 z s ≡ z
    caseNatZero z s = refl
    {-# REWRITE caseNatZero #-}

    caseNatSuc : ∀ n (z : a) (s : Nat → a) → caseNat (suc n) z s ≡ s n
    caseNatSuc n z s with predNat (suc n) (isEquality (suc n) 0)
    ... | m ⟨ refl ⟩ = refl
    {-# REWRITE caseNatSuc  #-}


  private
    fib' : Nat ↬ᴬ Nat
    fib' n =
      caseNat n (pure 0) λ n →
      caseNat n (pure 1) λ n →
      _+_ <$> recurse (suc n) <*> recurse n
  {-# COMPILE AGDA2HS fib' #-}

  open module @0 A = Acc (λ n → fib' n .desc)

  @0 ∀FibAcc : ∀ n → Acc n
  ∀FibAcc 0      = acc tt
  ∀FibAcc 1      = acc tt
  ∀FibAcc (2+ n) = acc (∀FibAcc (suc n) , ∀FibAcc n , tt)

  fib : Nat → Nat
  fib n = runTotal fib' n (∀FibAcc n)
  {-# COMPILE AGDA2HS fib #-}

  fibDepthBound : Nat → Nat → Maybe Nat
  fibDepthBound d n = runDepthBound fib' d n
  {-# COMPILE AGDA2HS fibDepthBound #-}

  fibSpec : Nat → Nat
  fibSpec 0      = 0
  fibSpec 1      = 1
  fibSpec (2+ n) = fibSpec (suc n) + fibSpec n

  -- reasoning
  module _ where
    open import GenRec.Total.Correctness as T using (Spec)
    import GenRec.DepthBound.Correctness as D

    private
      spec : Spec Nat (λ _ → Nat)
      spec = record {Pre = λ _ → ⊤; Post = λ n m → m ≡ fibSpec n}

      module @0 M = T.PartialCorrectness fib' spec
      module @0 N = D.Correctness fib' spec

      @0 fibInvariant : M.Invariant
      fibInvariant 0      _ = refl
      fibInvariant 1      _ = refl
      fibInvariant (2+ n) _ = tt , λ _ p₁ → tt , λ _ p₂ → cong₂ _+_ p₁ p₂

      @0 fibDBInvariant : N.Invariant
      fibDBInvariant ih 0 _ refl = refl
      fibDBInvariant ih 1 _ refl = refl
      fibDBInvariant {self} ih (2+ n) _ h
        with Just r ← self (suc n) in eq₁
        with Just s ← self n in eq₂
        with refl ← h
        = cong₂ _+_ (ih (suc n) _ eq₁) (ih n _ eq₂)

    @0 fib-correct : ∀ n → fib n ≡ fibSpec n
    fib-correct n = M.runTotal-correct fibInvariant n (∀FibAcc n) tt

    @0 fibDepthBound-correct : ∀ d n {r}
      → runDepthBound fib' d n ≡ Just r
      → r ≡ fibSpec n
    fibDepthBound-correct d n = N.runDepthBound-correct fibDBInvariant d n tt

--------------------------------------------------------------------------------
-- Example: Quick sort

module Quicksort where
  open import Haskell.Data.List

  private
    quicksort' : ⦃ Ord a ⦄ → List a ↬ᴬ List a
    quicksort' [] = pure []
    quicksort' (x ∷ xs) = case partition (_<= x) xs of λ where
      (small , big) →
        (λ small' big' → small' ++ x ∷ big')
          <$> recurse small
          <*> recurse big
  {-# COMPILE AGDA2HS quicksort' #-}

  quicksortDepthBound : ⦃ Ord a ⦄ → List a → Maybe (List a)
  quicksortDepthBound xs = runDepthBound quicksort' 100 xs
  {-# COMPILE AGDA2HS quicksortDepthBound #-}

  module @0 _ ⦃ _ : Ord a ⦄ where
    open import Data.Nat hiding (_+_; _*_)
    open import Data.Nat.Induction hiding (Acc; acc)
    open import Data.Nat.Properties
    open import Function using (_on_)
    open import Induction
    open import Induction.WellFounded hiding (Acc; acc)
    import Relation.Binary.Construct.On as On

    open Acc (λ x → quicksort' {a = a} x .desc)

    private

      _≺_ _≼_ : List a → List a → Type
      _≺_ = _<_ on lengthNat
      _≼_ = _≤_ on lengthNat

      ≺-wellFounded : WellFounded _≺_
      ≺-wellFounded = On.wellFounded lengthNat <-wellFounded

      open All ≺-wellFounded using () renaming (wfRec to ≺-rec)

      filter≼ : ∀ p xs → filter p xs ≼ xs
      filter≼ p [] = ≤-refl
      filter≼ p (x ∷ xs) with p x
      ... | True  = s≤s (filter≼ p xs)
      ... | False = ≤-trans (filter≼ p xs) (m≤n+m _ 1)

    ∀QuicksortAcc : ∀ xs → Acc xs
    ∀QuicksortAcc = ≺-rec _ Acc λ where
      [] rs → acc tt
      (x ∷ xs) rs →
        acc
          ( rs (s≤s (filter≼ (_<= x) xs))
          , rs (s≤s (filter≼ (not ∘ (_<= x)) xs))
          , tt )

  quicksort : ⦃ Ord a ⦄ → List a → List a
  quicksort xs = runTotal quicksort' xs (∀QuicksortAcc xs)
  {-# COMPILE AGDA2HS quicksort #-}

--------------------------------------------------------------------------------
-- Example: Paulson's normalisation function for if expressions

module Norm where

  data Expr : Type where
    Atom : String → Expr
    If   : (co th el : Expr) → Expr

  {-# COMPILE AGDA2HS Expr deriving (Show) #-}

  private
    norm : Expr ↬ Expr
    norm (Atom s) = pure (Atom s)
    norm (If (Atom s) th el) = do
      th' ← recurse th
      el' ← recurse el
      pure (If (Atom s) th' el')
    norm (If (If co th' el') th el) = do
      e₁ ← recurse (If th' th el)
      e₂ ← recurse (If el' th el)
      recurse (If co e₁ e₂)
  {-# COMPILE AGDA2HS norm #-}

  normaliseDepthBound : Expr → Maybe Expr
  normaliseDepthBound e = runDepthBound norm 100 e
  {-# COMPILE AGDA2HS normaliseDepthBound #-}

  private module @0 _ where
    open Acc (λ e → norm e .desc)

    -- results are normal forms, which terminate again
    again : ∀ {e} (rs : Acc e) → Acc (result e rs)
    again {Atom _}            (acc _)                = acc _
    again {If (Atom _) _ _}   (acc (r₁ , r₂ , _))    = acc (again r₁ , again r₂ , _)
    again {If (If _ _ _) _ _} (acc (_ , _ , rs , _)) = again rs

    normTotal : ∀ e → Acc e × (∀ {t f} → Acc t → Acc f → Acc (If e t f))
    normTotal (Atom _) = acc _ , λ rt rf → acc (rt , rf , _)
    normTotal (If co th el)
      using _   , ifCo ← normTotal co
      using rth , ifTh ← normTotal th
      using rel , ifEl ← normTotal el
      = ifCo rth rel , λ rt rf →
        let r₁ = ifTh rt rf
            r₂ = ifEl rt rf
        in acc (r₁ , r₂ , ifCo (again r₁) (again r₂) , _)

  normalise : Expr → Expr
  normalise e = runTotal norm e (normTotal e .fst)
  {-# COMPILE AGDA2HS normalise #-}

--------------------------------------------------------------------------------
-- Example: McCarthy's 91 function

module McCarthy where
  open import Haskell.Prelude using () renaming (_<_ to _<ᵇ_)
  open import Haskell.Prim using (the; it)

  open import Data.Nat.Base using (_∸_; s≤s)
  open import Data.Nat.Properties
  open import Relation.Nullary.Reflects using (ofʸ; ofⁿ)
  open import Data.Nat.Induction using (<-wellFounded)
  import Relation.Binary.Construct.On as On

  private
    @0 shrink : ∀ n m {k} → (n <ᵇ m + k) ≡ False → IsFalse (n <ᵇ m)
    shrink _       zero    _ = it
    shrink (suc n) (suc m) h = shrink n m h
    shrink zero    (suc m) ()

    f91' : Nat ↬ Nat
    f91' n =
      if n <ᵇ 101 then
        (do r ← recurse (11 + n); recurse (the Nat r))
      else
        pure (_-_ n 10 ⦃ shrink n 10 it ⦄)
  {-# COMPILE AGDA2HS f91' #-}

  spec91 : Nat → Nat
  spec91 n = 91 + (n ∸ 101)

  private module @0 _ where
    open import GenRec.Total.Correctness

    spec : Spec Nat (λ _ → Nat)
    spec = record {Pre = λ _ → ⊤; Post = λ n m → m ≡ spec91 n}

    open TotalCorrectness f91' spec (On.wellFounded (101 ∸_) <-wellFounded) public

    f91Invariant : Invariant
    f91Invariant n _ with n <ᵇ 101 | <ᵇ-reflects-< n 101
    ... | False | ofⁿ n≮101 = +-∸-assoc 91 (≮⇒≥ n≮101)
    ... | True  | ofʸ (s≤s n≤100)
      rewrite ∸-suc n≤100 | m≤n⇒m∸n≡0 (m≤n⇒m≤1+n n≤100)
      = s≤s (∸-monoˡ-≤ n (m≤m+n 90 10)) , _ , λ where
          _ refl → s≤s (∸-monoʳ-≤ 100 (m≤n+m∸n n 90)) , _ , λ where
            _ refl → cong (91 +_) (m≤n⇒m∸n≡0 (∸-monoˡ-≤ 90 n≤100))

  f91 : Nat → Nat
  f91 n = runTotal f91' n (runTotal-correct f91Invariant n _ .fst)
  {-# COMPILE AGDA2HS f91 #-}

  @0 f91-correct : ∀ n → f91 n ≡ spec91 n
  f91-correct n = runTotal-correct f91Invariant n _ .snd
