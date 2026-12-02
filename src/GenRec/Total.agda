module GenRec.Total where

open import Haskell.Prelude hiding (s; t)
open import Haskell.Extra.Sigma
open import Haskell.Extra.Erase
open import Haskell.Extra.Refinement
open import Haskell.Law.Equality using (subst; cong; sym; trans)

open import GenRec.Class
open import GenRec.Inline
open import GenRec.Reflection
open import GenRec.Size

private
  variable
    i : Type
    o : @0 i → Type
    @0 s t : Size

--------------------------------------------------------------------------------

data Desc (i : Type) (o : @0 i → Type) (a : Type) : Type where
  Ret  : a → Desc i o a
  Call : ∀ x → (o x → Desc i o a) → Desc i o a

private
  pureDesc : a → Desc i o a
  pureDesc = Ret

  bindDesc : Desc i o a → (a → Desc i o b) → Desc i o b
  bindDesc (Ret a)    k = k a
  bindDesc (Call x j) k = Call x λ o → bindDesc (j o) k

  recurseDesc : (x : i) → Desc i o (o x)
  recurseDesc x = Call x Ret

instance
  iFunctorDesc     : Functor (Desc i o)
  iApplicativeDesc : Applicative (Desc i o)
  iMonadDesc       : Monad (Desc i o)

  iFunctorDesc     = record {DefaultFunctor (functorVia pureDesc bindDesc)}
  iApplicativeDesc = record {DefaultApplicative (applicativeVia pureDesc bindDesc)}
  iMonadDesc       = record {DefaultMonad (monadVia bindDesc)}

  iRecurseDesc : Recurse i o (Desc i o)
  iRecurseDesc .recurse = recurseDesc

--------------------------------------------------------------------------------

private module Graph (@0 recDesc : ∀ x → Desc i o (o x)) where

  @0 Graph : (x : i) (y : o x) (@0 s : Size) → Type
  data @0 GraphOf (desc : Desc i o a) (y : a) (@0 s : Size) : Type
  @0 GraphStep : (desc : Desc i o a) (y : a) (@0 s : Size) → Type

  Graph x y = GraphOf (recDesc x) y

  data GraphOf desc y s where
    con : ⦃ @0 _ : s ≡ suc t ⦄ → GraphStep desc y t → GraphOf desc y s

  GraphStep (Ret y')   y s = y ≡ y'
  GraphStep (Call x d) y s = Σ[ z ∈ _ ] Graph x z s × GraphStep (d z) y s

  -- given a evaluation graph described by 'desc', realise the result computationally
  Eval : @0 Desc i o a → @0 Size → Type
  Eval desc s = ∀ {@0 y} → @0 GraphOf desc y s → Singleton y
  {-# COMPILE AGDA2HS Eval inline #-}

  EvalSelf : @0 Size → Type
  EvalSelf s = ∀ x → Eval (recDesc x) s
  {-# COMPILE AGDA2HS EvalSelf inline #-}


private module @0 _ {recDesc : ∀ x → Desc i o (o x)} where
  open Graph recDesc

  -- invert Graph

  invertRet : {x y : a}
    → GraphOf (Ret x) y s
    → y ≡ x
  invertRet (con eq) = eq

  invertBindStep : (d₁ : Desc i o a) (d₂ : a → Desc i o b) (y : b)
    → GraphStep (d₁ >>= d₂) y s
    → Σ[ x ∈ a ] GraphStep d₁ x s × GraphStep (d₂ x) y s
  invertBindStep (Ret x) _ z g = x , (refl , g)
  invertBindStep (Call x d₁) d₂ y (z , (g₁ , g₂)) =
    let _ , (g₃ , g₄) = invertBindStep (d₁ z) d₂ y g₂ in
    _ , ((_ , (g₁ , g₃)) , g₄)

  invertBind : (d₁ : Desc i o a) (d₂ : a → Desc i o b) {y : b}
    → GraphOf (d₁ >>= d₂) y s
    → Σ[ x ∈ a ] GraphOf d₁ x s × GraphOf (d₂ x) y s
  invertBind d₁ d₂ {y} (con g) =
    let _ , (g₁ , g₂) = invertBindStep d₁ d₂ y g in
    _ , (con g₁ , con g₂)

--------------------------------------------------------------------------------

module Acc (recDesc : ∀ x → Desc i o (o x)) where

  data Acc (x : i) : Type
  AccStep : (desc : Desc i o a) → Type

  result     : ∀ x → @0 Acc x → o x
  resultStep : (desc : Desc i o a) → @0 AccStep desc → a

  data Acc x where
    acc : AccStep (recDesc x) → Acc x

  AccStep (Ret _)    = ⊤
  AccStep (Call x d) = Σ[ rs ∈ Acc x ] AccStep (d (result x rs))

  result x (acc rs) = resultStep (recDesc x) rs

  resultStep (Ret y)    tt          = y
  resultStep (Call x d) (rs₁ , rs₂) = resultStep (d (result x rs₁)) rs₂

  -- Acc is a proposition

  isPropAcc     : ∀ {x} (rs rs′ : Acc x) → rs ≡ rs′
  isPropAccStep : (m : Desc i o a) (rs rs′ : AccStep m) → rs ≡ rs′

  isPropAcc {x} (acc rs) (acc rs′) = cong acc (isPropAccStep (recDesc x) rs rs′)

  isPropAccStep (Ret x) tt tt = refl
  isPropAccStep (Call x k) (rs₁ , rs₂) (rs₁′ , rs₂′)
    rewrite isPropAcc rs₁ rs₁′
    rewrite isPropAccStep (k _) rs₂ rs₂′
    = refl

  result-irr-Acc : ∀ {x} (rs rs′ : Acc x) → result x rs ≡ result x rs′
  result-irr-Acc rs rs′ rewrite isPropAcc rs rs′ = refl


private module @0 _ {recDesc : ∀ x → Desc i o (o x)} where
  open import Data.Nat.Base using (_≤_; s≤s; _⊔_)
  open import Data.Nat.Properties using (≤-refl; m⊔n≤o⇒m≤o; m⊔n≤o⇒n≤o)

  open Graph recDesc
  open Acc   recDesc

  size     : ∀ x → Acc x → Size
  sizeStep : (d : Desc i o a) → AccStep d → Size

  size x (acc rs) = suc (sizeStep (recDesc x) rs)

  sizeStep (Ret _)    tt          = 0
  sizeStep (Call x d) (rs₁ , rs₂) = size x rs₁ ⊔ sizeStep (d _) rs₂

  -- Convert Acc to Graph

  Acc≤→Graph         : ∀ x (rs : Acc x) → size x rs ≤ s → Graph x (result x rs) s
  AccStep≤→GraphStep : (d : Desc i o a) (rs : AccStep d) → sizeStep d rs ≤ s → GraphStep d (resultStep d rs) s

  Acc≤→Graph x (acc rs) (s≤s h) = con (AccStep≤→GraphStep (recDesc x) rs h)

  AccStep≤→GraphStep (Ret _) tt _ = refl
  AccStep≤→GraphStep (Call x d) (rs₁ , rs₂) h =
    let g₁ = Acc≤→Graph x rs₁ (m⊔n≤o⇒m≤o _ _ h)
        g₂ = AccStep≤→GraphStep (d _) rs₂ (m⊔n≤o⇒n≤o _ _ h)
    in _ , (g₁ , g₂)

  Acc→Graph : ∀ x (rs : Acc x) → Graph x (result x rs) (size x rs)
  Acc→Graph x rs = Acc≤→Graph x rs ≤-refl

--------------------------------------------------------------------------------

record Total (i : Type) (o : @0 i → Type) (a : Type) : Type where
  no-eta-equality
  constructor MkTotal
  field
    @0 {desc} : Desc i o a
    unTotal :
      {@0 selfDesc : ∀ x → Desc i o (o x)} (let open Graph selfDesc)
      -- given a function that realises the result of 'selfDesc x'
      → (self : ■ (λ t → ∀ x → Eval (selfDesc x) t) s)
      -- realise the result of 'desc'
      → Eval desc s

open Total public

{-# COMPILE AGDA2HS Total newtype #-}

-- we can reason about program behavior only by the 'desc' field
{-# DISPLAY MkTotal {desc = desc} _ = desc #-}
{-# DISPLAY desc m = m #-}

module _ (prog : RecProg (Total i o) i o) where
  private open module @0 G = Graph (λ x → prog x .desc)
  private open module @0 A = Acc (λ x → prog x .desc)

  opaque
    runTotal : ∀ x → @0 Acc x → o x
    runTotal = λ x rs → go .force x (Acc→Graph x rs) .value
      module RunTotal where
        go : ■ EvalSelf s
        go .force ⦃ refl ⦄ x r = prog x .unTotal go r
    {-# COMPILE AGDA2HS runTotal #-}
    {-# FOREIGN AGDA2HS {-# INLINE runTotal #-} #-}

    runTotalInline : ∀ x → @0 Acc x → o x
    runTotalInline = λ x rs → go .force x (Acc→Graph x rs) .value
      module RunTotalInline where
        go : ■ EvalSelf s
        go .force ⦃ refl ⦄ x r = inline prog x .unTotal go r
    {-# COMPILE AGDA2HS runTotalInline #-}
    {-# FOREIGN AGDA2HS {-# INLINE runTotalInline #-} #-}

    @0 runTotal-result : ∀ x (@0 rs : Acc x) → runTotal x rs ≡ result x rs
    runTotal-result x rs = sym (RunTotal.go .force x _ .proof)

    @0 runTotalInline-result : ∀ x (@0 rs : Acc x) → runTotalInline x rs ≡ result x rs
    runTotalInline-result x rs = sym (RunTotalInline.go .force x _ .proof)


  @0 runTotal-irr-Acc : ∀ {x} (rs rs′ : Acc x) → runTotal x rs ≡ runTotal x rs′
  runTotal-irr-Acc rs rs′ = cong (λ rs → runTotal _ rs) (isPropAcc rs rs′)

  @0 runTotalInline-irr-Acc : ∀ {x} (rs rs′ : Acc x) → runTotalInline x rs ≡ runTotalInline x rs′
  runTotalInline-irr-Acc rs rs′ = cong (λ rs → runTotalInline _ rs) (isPropAcc rs rs′)


private
  module _
    {@0 selfDesc : ∀ x → Desc i o (o x)} (let open Graph selfDesc)
    (self : ■ EvalSelf s)
    where opaque

    pureTotal' : (x : a) → Eval (pure x) s
    pureTotal' x g = x ⟨ invertRet g ⟩
    {-# COMPILE AGDA2HS pureTotal' inline #-}

    bindTotal' : (m : Total i o a) (k : a → Total i o b)
      → Eval (m .desc >>= λ x → k x .desc) s
    bindTotal' m k g =
      let @0 _ , (g₁ , g₂) = invertBind (m .desc) (λ x → k x .desc) g
          x ⟨ eq ⟩ = m .unTotal self g₁
          @0 g₂ = subst (λ z → GraphOf (k z .desc) _ s) eq g₂
      in k x .unTotal self g₂
    {-# COMPILE AGDA2HS bindTotal' inline #-}

    recurseTotal' : (x : i) → Eval (recurse x) s
    recurseTotal' x = λ where (con (_ , (g , refl))) → self .force x g
    {-# COMPILE AGDA2HS recurseTotal' inline #-}


  pureTotal : a → Total i o a
  pureTotal x = MkTotal λ self → pureTotal' self x
  {-# COMPILE AGDA2HS pureTotal #-}

  bindTotal : Total i o a → (a → Total i o b) → Total i o b
  bindTotal m k = MkTotal λ self → bindTotal' self m k
  {-# COMPILE AGDA2HS bindTotal #-}

  recurseTotal : (x : i) → Total i o (o x)
  recurseTotal x = MkTotal λ self → recurseTotal' self x
  {-# COMPILE AGDA2HS recurseTotal #-}


instance
  iFunctorTotal     : Functor (Total i o)
  iApplicativeTotal : Applicative (Total i o)
  iMonadTotal       : Monad (Total i o)

  iFunctorTotal     = record {DefaultFunctor (functorVia pureTotal bindTotal)}
  iApplicativeTotal = record {DefaultApplicative (applicativeVia pureTotal bindTotal)}
  iMonadTotal       = record {DefaultMonad (monadVia bindTotal)}

  iRecurseTotal : Recurse i o (Total i o)
  iRecurseTotal .recurse = recurseTotal

  {-# COMPILE AGDA2HS iFunctorTotal     #-}
  {-# COMPILE AGDA2HS iApplicativeTotal #-}
  {-# COMPILE AGDA2HS iMonadTotal       #-}
  {-# COMPILE AGDA2HS iRecurseTotal     #-}
