module GenRec.Example
  (fib, fibDepthBound, quicksortDepthBound, quicksort, Expr(..), normaliseDepthBound, normalise, f91)
where

import qualified Data.List (partition)
import GenRec.Class (RecProg, Recurse(recurse))
import GenRec.DepthBound (runDepthBound)
import GenRec.Total (runTotal)
import Numeric.Natural (Natural)

fib' ::
       (Applicative m, Recurse Natural Natural m) =>
       RecProg m Natural Natural
fib' n
  = if n == 0 then pure 0 else
      case pred n of
          n -> if n == 0 then pure 1 else
                 case pred n of
                     n -> (+) <$> recurse (succ n) <*> recurse n

{-# INLINE fib' #-}

fib :: Natural -> Natural
fib n = runTotal fib' n

fibDepthBound :: Natural -> Natural -> Maybe Natural
fibDepthBound d n = runDepthBound fib' d n

quicksort' ::
             (Ord a, Applicative m, Recurse [a] [a] m) => RecProg m [a] [a]
quicksort' [] = pure []
quicksort' (x : xs)
  = case Data.List.partition (<= x) xs of
        (small, big) -> (\ small' big' -> small' ++ (x : big')) <$>
                          recurse small
                          <*> recurse big

{-# INLINE quicksort' #-}

quicksortDepthBound :: Ord a => [a] -> Maybe [a]
quicksortDepthBound xs = runDepthBound quicksort' 100 xs

quicksort :: Ord a => [a] -> [a]
quicksort xs = runTotal quicksort' xs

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

{-# INLINE norm #-}

normaliseDepthBound :: Expr -> Maybe Expr
normaliseDepthBound e = runDepthBound norm 100 e

normalise :: Expr -> Expr
normalise e = runTotal norm e

f91' ::
       (Monad m, Recurse Natural Natural m) => RecProg m Natural Natural
f91' n
  = if n < 101 then
      do r <- recurse (11 + n)
         recurse (r :: Natural)
      else pure (n - 10)

{-# INLINE f91' #-}

f91 :: Natural -> Natural
f91 n = runTotal f91' n

