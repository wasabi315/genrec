{-# LANGUAGE ScopedTypeVariables #-}
module GenRec.DepthBound
  (DepthBound(..), runDepthBound)
where

import GenRec.Class (RecProg, Recurse(recurse))
import Numeric.Natural (Natural)

newtype DepthBound i o a = DepthBound{unDepthBound ::
                                      (i -> Maybe o) -> Maybe a}

runDepthBound ::
              forall i o .
                RecProg (DepthBound i o) i o -> Natural -> i -> Maybe o
runDepthBound f = \ d -> go (succ d)
  where
    go :: Natural -> i -> Maybe o
    go d x = if d == 0 then Nothing else step x (pred d)
    step :: i -> Natural -> Maybe o
    step x d = unDepthBound (f x) (go d)

{-# INLINE runDepthBound #-}

pureDB :: a -> DepthBound i o a
pureDB x = DepthBound (\ _ -> Just x)

bindDB ::
       DepthBound i o a -> (a -> DepthBound i o b) -> DepthBound i o b
bindDB m k
  = DepthBound
      (\ self ->
         do x <- unDepthBound m self
            unDepthBound (k x) self)

instance Functor (DepthBound i o) where
    fmap = \ f m -> bindDB m (pureDB . f)

instance Applicative (DepthBound i o) where
    pure = pureDB
    (<*>) = \ mf m -> bindDB mf (<$> m)

instance Monad (DepthBound i o) where
    (>>=) = bindDB

instance Recurse i o (DepthBound i o) where
    recurse x = DepthBound (\ self -> self x)

