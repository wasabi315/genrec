{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE UndecidableInstances #-}

module GenRec.Class
  (Recurse(..), RecProg)
where

class Recurse i o m where
    recurse :: i -> m o

type RecProg m i o = i -> m o

