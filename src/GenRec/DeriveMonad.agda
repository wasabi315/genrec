module GenRec.DeriveMonad where

open import Data.List.Base as List using (List; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base
open import Data.Product.Base
open import Data.Unit.Base
open import Function.Base
open import Reflection
open import Reflection.AST.Term
open import Reflection.TCM
open import Reflection.TCM.Syntax
open import Agda.Builtin.Reflection using (pragmaCompile)

import Haskell.Prelude as Hs

--------------------------------------------------------------------------------
-- Generate Functor/Applicative/Monad instances from pure and bind

private
  functorOf     : ∀ {f} → Hs.DefaultFunctor f → Hs.Functor f
  applicativeOf : ∀ {f} → Hs.ApplicativeFrom<*> f → Hs.Applicative f
  monadOf       : ∀ {m} → Hs.DefaultMonad m → Hs.Monad m
   -- must be in the middle!
  {-# INLINE functorOf     #-}
  {-# INLINE applicativeOf #-}
  {-# INLINE monadOf       #-}
  functorOf d     = record {Hs.DefaultFunctor d}
  applicativeOf d = record {Hs.ApplicativeFrom<*> d}
  monadOf d       = record {Hs.DefaultMonad d}

  infix -2 _↦_
  pattern _↦_ meth t = clause [] (vArg (proj meth) ∷ []) t
  pattern #_ x = var x []
  pattern _[_,_] x t u = def x (vArg t ∷ vArg u ∷ [])

  -- ∀ {xs} → C (M xs), given M : (xs : As) → Type → Type
  instanceType : Name → Name → Type → Type
  instanceType C M ty = go ty 0
    where
      go : Type → ℕ → Type
      go (Π[ x ∶ arg _ a ] b@(pi _ _)) n = hΠ[ x ∶ a ] go b (suc n)
      go _ n = def C (vArg (def M (List.map (vArg ∘ #_) (List.downFrom n))) ∷ [])

deriveMonad : Name → Name → Name → Name → Name → TC ⊤
deriveMonad iF iA iM `pure `bind = do
  just M ← getType `pure <&> getName ∘ proj₂ ∘ stripPis
    where _ → typeErrorFmt "deriveMonad: cannot find the monad in the type of pure"
  ty ← getType M

  let define : Name → Name → Name → List Clause → TC ⊤
      define iX C mkC meths = do
        declareDef (iArg iX) $ instanceType C M ty
        defineFun iX $ clause [] [] (def mkC (vArg (pat-lam meths []) ∷ [])) ∷ []

  define iF (quote Hs.Functor) (quote functorOf) $
    -- fmap f m = bind m (pure ∘ f)
    (quote Hs.DefaultFunctor.fmap ↦
      vLam "f" $ vLam "m" $
        `bind [ # 0 , quote Hs._∘_ [ def `pure [] , # 1 ] ]) ∷ []

  define iA (quote Hs.Applicative) (quote applicativeOf) $
    (quote Hs.ApplicativeFrom<*>.pure ↦ def `pure []) ∷
    -- mf <*> m = bind mf (λ f → f <$> m)
    (quote Hs.ApplicativeFrom<*>._<*>_ ↦
      vLam "mf" $ vLam "m" $
        `bind [ # 1 , vLam "f" (quote Hs._<$>_ [ # 0 , # 1 ]) ]) ∷ []

  define iM (quote Hs.Monad) (quote monadOf) $
    (quote Hs.DefaultMonad._>>=_ ↦ def `bind []) ∷ []

-- also compiled by agda2hs
deriveMonadHs : Name → Name → Name → Name → Name → TC ⊤
deriveMonadHs iF iA iM `pure `bind = do
  deriveMonad iF iA iM `pure `bind
  let compile = flip (pragmaCompile "AGDA2HS") ""
  compile iF; compile iA; compile iM
