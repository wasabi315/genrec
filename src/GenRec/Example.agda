module GenRec.Example where

open import Haskell.Prelude hiding (_<_; All; _,_,_) renaming (_,_ to infixr 4 _,_)
open import Haskell.Law.Equality using (cong)
open import Haskell.Extra.Sigma renaming (_,_ to infixr 4 _,_)

open import GenRec.Class
open import GenRec.OpenRec
open import GenRec.DepthBound

--------------------------------------------------------------------------------
-- Example: Naive Fibonacci

module Fib where
  open import Haskell.Prelude using (_<_)
  open import Haskell.Law.Equality using (cong₂)
  open import Haskell.Extra.Dec using (ifDec; iDecIsFalse)
  open import Data.Nat.Base using (2+)
  open import Induction.WellFounded

  private
    fib' : Nat ↬ Nat
    fib' n = ifDec (iDecIsFalse {n < 2})
      (do
        let k = n - 2
        r ← recurse (suc k)
        s ← recurse k
        pure (r + s))
      (pure n)
  {-# COMPILE AGDA2HS fib' #-}

  fibDepthBound : Nat → Nat → Maybe Nat
  fibDepthBound d n = runDepthBound fib' d n
  {-# COMPILE AGDA2HS fibDepthBound #-}

  open ByAcc fib'

  private
    @0 ∀FibAcc : WellFounded _↜_
    ∀FibAcc 0      = acc λ ()
    ∀FibAcc 1      = acc λ ()
    ∀FibAcc (2+ n) = acc λ where
      here           → ∀FibAcc (suc n)
      (there _ here) → ∀FibAcc n

  fib : Nat → Nat
  fib n = runOpenRec n (∀FibAcc n)
  {-# COMPILE AGDA2HS fib #-}

  @0 fib-unfold : ∀ n → fib (2+ n) ≡ fib (suc n) + fib n
  fib-unfold n = runOpenRec-unfold ∀FibAcc (2+ n)

  _ : ∀ n → fib (2+ n) ≡ fib (suc n) + fib n
  _ = λ _ → refl

  fibSpec : Nat → Nat
  fibSpec 0      = 0
  fibSpec 1      = 1
  fibSpec (2+ n) = fibSpec (suc n) + fibSpec n

  -- reasoning
  module _ where
    open import GenRec.OpenRec.Correctness as T using (Spec)
    import GenRec.DepthBound.Correctness as D

    private
      spec : Spec Nat (λ _ → Nat)
      spec = record {Pre = λ _ → ⊤; Post = λ n m → m ≡ fibSpec n}

      module M = T.PartialCorrectness fib' spec
      module N = D.Correctness fib' spec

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
    fib-correct n = M.runOpenRec-correct fibInvariant n (∀FibAcc n) tt

    @0 fibDepthBound-correct : ∀ d n {r}
      → runDepthBound fib' d n ≡ Just r
      → r ≡ fibSpec n
    fibDepthBound-correct d n = N.runDepthBound-correct fibDBInvariant d n tt

--------------------------------------------------------------------------------
-- Example: Quick sort

module Quicksort where
  open import Haskell.Data.List using (partition)

  private
    quicksort' : ⦃ Ord a ⦄ → List a ↬ List a
    quicksort' [] = pure []
    quicksort' (x ∷ xs) = case partition (_<= x) xs of λ where
      (small , big) → do
        small' ← recurse small
        big' ← recurse big
        pure $ small' ++ x ∷ big'
  {-# COMPILE AGDA2HS quicksort' #-}

  quicksortDepthBound : ⦃ Ord a ⦄ → List a → Maybe (List a)
  quicksortDepthBound xs = runDepthBound quicksort' 100 xs
  {-# COMPILE AGDA2HS quicksortDepthBound #-}

  module _ ⦃ _ : Ord a ⦄ where
    open import Data.Nat.Base using (_<_; _≤_; s≤s)
    open import Data.Nat.Induction using (<-wellFounded)
    open import Data.Nat.Properties using (≤-refl; m≤n⇒m≤1+n)
    open import Induction.WellFounded using (WellFounded; module Subrelation)
    import Relation.Binary.Construct.On as On

    open ByAcc (quicksort' {a = a})

    private
      filter-length : ∀ p (xs : List a) → lengthNat (filter p xs) ≤ lengthNat xs
      filter-length p [] = ≤-refl
      filter-length p (x ∷ xs) with p x
      ... | True  = s≤s (filter-length p xs)
      ... | False = m≤n⇒m≤1+n (filter-length p xs)

      @0 lem : ∀ xs {ys} → ys ↜ xs → lengthNat ys < lengthNat xs
      lem (x ∷ xs) here           = s≤s (filter-length (_<= x) xs)
      lem (x ∷ xs) (there _ here) = s≤s (filter-length (not ∘ (_<= x)) xs)

    @0 ∀QuicksortAcc : WellFounded _↜_
    ∀QuicksortAcc =
      Subrelation.wellFounded (λ {_ xs} → lem xs)
        (On.wellFounded lengthNat <-wellFounded)

    quicksort : List a → List a
    quicksort xs = runOpenRec xs (∀QuicksortAcc xs)
    {-# COMPILE AGDA2HS quicksort #-}

    @0 quicksort-unfold-cons : ∀ x xs
      → quicksort (x ∷ xs)
      ≡ (let small , big = partition (_<= x) xs
         in quicksort small ++ x ∷ quicksort big)
    quicksort-unfold-cons x xs = runOpenRec-unfold ∀QuicksortAcc (x ∷ xs)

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

  open ByDom norm

  private module @0 _ where

    -- results are normal forms, which terminate again
    again : ∀ {e} (rs : Dom e) → Dom (result e rs)
    again {Atom _}            (dom _)                = dom _
    again {If (Atom _) _ _}   (dom (r₁ , r₂ , _))    = dom (again r₁ , again r₂ , _)
    again {If (If _ _ _) _ _} (dom (_ , _ , rs , _)) = again rs

    normTotal : ∀ e → Dom e × (∀ {t f} → Dom t → Dom f → Dom (If e t f))
    normTotal (Atom _) = dom _ , λ rt rf → dom (rt , rf , _)
    normTotal (If co th el)
      using _   , ifCo ← normTotal co
      using rth , ifTh ← normTotal th
      using rel , ifEl ← normTotal el
      = ifCo rth rel , λ rt rf →
        let r₁ = ifTh rt rf
            r₂ = ifEl rt rf
        in dom (r₁ , r₂ , ifCo (again r₁) (again r₂) , _)

  normalise : Expr → Expr
  normalise e = runOpenRec e (normTotal e .fst)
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

  open ByAcc f91'

  spec91 : Nat → Nat
  spec91 n = 91 + (n ∸ 101)

  private module @0 _ where
    open import GenRec.OpenRec.Correctness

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
  f91 n = runOpenRec n (runOpenRec-correct f91Invariant n _ .fst)
  {-# COMPILE AGDA2HS f91 #-}

  @0 f91-correct : ∀ n → f91 n ≡ spec91 n
  f91-correct n = runOpenRec-correct f91Invariant n _ .snd
