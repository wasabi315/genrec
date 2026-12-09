{-# LANGUAGE ScopedTypeVariables #-}
module GenRec.Example
  (fibDepthBound, fib, quicksortDepthBound, quicksort, Expr(..), normaliseDepthBound, normalise, f91)
where

import qualified Data.List (partition)
import GenRec.Class (RecProg, Recurse(recurse))
import GenRec.DepthBound (runDepthBound)
import GenRec.OpenRec ()
import qualified GenRec.OpenRec as ByAcc (runOpenRec)
import Numeric.Natural (Natural)

fib' ::
       (Monad m, Recurse Natural Natural m) => RecProg m Natural Natural
fib' n
  = if not (n < 2) then
      do r <- recurse (succ (n - 2))
         s <- recurse (n - 2)
         pure (r + s)
      else pure n

fibDepthBound :: Natural -> Natural -> Maybe Natural
fibDepthBound d n = runDepthBound fib' d n

fib :: Natural -> Natural
fib n = ByAcc.runOpenRec fib' n

quicksort' ::
             (Ord a, Monad m, Recurse [a] [a] m) => RecProg m [a] [a]
quicksort' [] = pure []
quicksort' (x : xs)
  = case Data.List.partition (<= x) xs of
        (small, big) -> do small' <- recurse small
                           big' <- recurse big
                           pure $ small' ++ (x : big')

quicksortDepthBound :: Ord a => [a] -> Maybe [a]
quicksortDepthBound xs = runDepthBound quicksort' 100 xs

quicksort :: forall a . Ord a => [a] -> [a]
quicksort xs = ByAcc.runOpenRec quicksort' xs

data Expr = Atom String
          | If Expr Expr Expr
              deriving (Show)

norm :: (Monad m, Recurse Expr Expr m) => RecProg m Expr Expr
norm (Atom s) = pure (Atom s)
norm (If (Atom s) th el)
  = do th' <- recurse th
       el' <- recurse el
       pure (If (Atom s) th' el')
norm (If (If co th' el') th el)
  = do e₁ <- recurse (If th' th el)
       e₂ <- recurse (If el' th el)
       recurse (If co e₁ e₂)

normaliseDepthBound :: Expr -> Maybe Expr
normaliseDepthBound e = runDepthBound norm 100 e

normalise :: Expr -> Expr
normalise e = ByAcc.runOpenRec norm e

f91' ::
       (Monad m, Recurse Natural Natural m) => RecProg m Natural Natural
f91' n
  = if n < 101 then
      do r <- recurse (11 + n)
         recurse (r :: Natural)
      else pure (n - 10)

f91 :: Natural -> Natural
f91 n = ByAcc.runOpenRec f91' n

