{-# LANGUAGE ScopedTypeVariables #-}
module GenRec.OpenRec
  (OpenRec(..), runOpenRec)
where

import GenRec.Class (RecProg, Recurse(recurse))

newtype OpenRec i o a = MkOpenRec{unOpenRec :: (i -> o) -> a}

pureOpenRec :: a -> OpenRec i o a
pureOpenRec = \ x -> MkOpenRec (go x)
  where
    go :: a -> (i -> o) -> a
    go x _ = x

bindOpenRec ::
            OpenRec i o a -> (a -> OpenRec i o b) -> OpenRec i o b
bindOpenRec = \ m k -> MkOpenRec (go m k)
  where
    go :: OpenRec i o a -> (a -> OpenRec i o b) -> (i -> o) -> b
    go m k self
      = unOpenRec (k (unOpenRec m (\ y -> self y))) (\ y -> self y)

recurseOpenRec :: i -> OpenRec i o o
recurseOpenRec = \ x -> MkOpenRec (go x)
  where
    go :: i -> (i -> o) -> o
    go x self = self x

instance Functor (OpenRec i o) where
    fmap = \ f m -> bindOpenRec m (pureOpenRec . f)

instance Applicative (OpenRec i o) where
    pure = pureOpenRec
    (<*>) = \ mf m -> bindOpenRec mf (<$> m)

instance Monad (OpenRec i o) where
    (>>=) = bindOpenRec

instance Recurse i o (OpenRec i o) where
    recurse = recurseOpenRec

runOpenRec :: forall i o . RecProg (OpenRec i o) i o -> i -> o
runOpenRec prog = \ x -> go x
  where
    go :: i -> o
    go x = unOpenRec (prog x) (\ y -> go y)

{-# INLINE runOpenRec #-}

