{-# LANGUAGE ViewPatterns #-}

module Flex.Geometry.Line
  ( Direction (Away, Toward)
  , away
  , toward
  , dependent
  , largestInDirection
  , Line (through, v)
  , linePoints
  , linePointV
  , lineAt
  , Ray (line)
  , rayPointV
  , rayAt
  , Segment (direction, interval)
  , data Segment
  , segment
  , start
  , midpoint
  , end
  , endpoints
  , segmentAt
  , rightward
  , upward
  ) where

import Flex.Geometry.Hyperplane
import Flex.Geometry.Point
import Flex.Math
import Flex.Math.Category (type (~>) (OrdArrow))
import Flex.Math.Optics

import Data.Bool
import Data.Functor qualified as Data
import Data.Interval
import Data.Kind (Type)
import Data.Maybe
import Data.Type.Ord (type (>))
import GHC.Err (error)
import GHC.Records
import Text.Show (Show (showsPrec), ShowS, showParen, showString)

data Direction
  = Away
  | Toward
  deriving (Eq, Ord, Show)

away :: Direction -> Direction
away = \case
  Away -> Toward
  Toward -> Away
{-# INLINE away #-}

toward ::
  (KnownNat n, Eq x, Ring x, Conjugate x, Signed x) =>
  V n x -> V n x -> Maybe Direction
toward that me = do
  let dot = that <•> me
      dsq = quadrance that * quadrance me
  if
    | dsq == zero -> nil
    | dsq == dot * dot -> case sign dot of
        Positive -> pure Toward
        Unsigned -> nil
        Negative -> pure Away
    | otherwise -> nil
{-# INLINE toward #-}

dependent ::
  (KnownNat n, Eq x, Ring x, Conjugate x, Signed x) => V n x -> V n x -> Bool
dependent u v = quadrance u * quadrance v == zero || isJust (toward u v)
{-# INLINE dependent #-}

largestInDirection ::
  (KnownNat n, Eq x, Ring x, Conjugate x, Signed x) =>
  V n x -> Point n x -> Point n x -> Point n x
largestInDirection dir u v = case compareInDirection dir u v of
  LT -> u
  EQ -> max u v
  GT -> v
{-# INLINE largestInDirection #-}

type Line :: Natural -> Type -> Type
data Line n x = Line
  { through :: !(Point n x)
  , v :: !(V n x)
  }
  deriving (Eq, Ord, Show, Data.Functor)

instance Morphisms (->) (->) (Line n) where
  morphism :: (x -> y) -> Line n x -> Line n y
  morphism = Data.fmap
  {-# INLINE morphism #-}

linePoints ::
  (KnownNat n, Eq x, AdditiveGroup x) =>
  Point n x -> Point n x -> Maybe (Line n x)
linePoints a b = guard (a /= b) >> pure (Line a (b -. a))
{-# INLINE linePoints #-}

linePointV ::
  (KnownNat n, Eq x, AdditiveGroup x) =>
  Point n x -> V n x -> Maybe (Line n x)
linePointV p v = guard (v /= zero) >> pure (Line p v)
{-# INLINE linePointV #-}

lineAt ::
  (Addition x x x, Multiplication x x x) =>
  Line n x -> x -> Point n x
lineAt line t = Point (line.through.v + (t *. line.v))
{-# INLINE lineAt #-}

instance
  (Addition x x x, Multiplication x x x) =>
  HasField "at" (Line n x) (x -> Point n x)
  where
  getField :: Line n x -> x -> Point n x
  getField = lineAt
  {-# INLINE getField #-}

type Ray :: Natural -> Type -> Type
newtype Ray n x = Ray {line :: Line n x}
  deriving (Eq, Ord, Show, Data.Functor)

instance Morphisms (->) (->) (Ray n) where
  morphism :: (x -> y) -> Ray n x -> Ray n y
  morphism = Data.fmap
  {-# INLINE morphism #-}

rayPointV ::
  (KnownNat n, Eq x, AdditiveGroup x) =>
  Point n x -> V n x -> Maybe (Ray n x)
rayPointV p v = morphism Ray (linePointV p v)
{-# INLINE rayPointV #-}

rayAt ::
  (Absolute x x, Addition x x x, Multiplication x x x) =>
  Ray n x -> x -> Point n x
rayAt (Ray line) x = lineAt line (absolute x)
{-# INLINE rayAt #-}

instance
  (Absolute x x, Addition x x x, Multiplication x x x) =>
  HasField "at" (Ray n x) (x -> Point n x)
  where
  getField :: Ray n x -> x -> Point n x
  getField = rayAt
  {-# INLINE getField #-}

type Segment :: Natural -> Type -> Type
data Segment n x = MkSegment
  { direction :: Direction
  , interval :: Interval (Point n x)
  }
  deriving (Eq)

pattern Segment ::
  (KnownNat n, Ord x) => Point n x -> Point n x -> Segment n x
pattern Segment p q <- (endpoints -> [p, q])
 where
  Segment p q = case segment Toward p q of
    Nothing -> error "Flex.Geometry.Line.Segment: same point"
    Just seg -> seg
{-# INLINE Segment #-}
{-# COMPLETE Segment #-}

instance (KnownNat n, Ord x, Show x) => Show (Segment n x) where
  showsPrec :: Int -> Segment n x -> ShowS
  showsPrec prec (Segment p q) =
    showParen
      (prec > 10)
      ( showString "Segment "
          . showsPrec 11 p
          . showString " "
          . showsPrec 11 q
      )
  {-# INLINE showsPrec #-}

_direction :: Lens' (Segment n x) Direction
_direction = lens (.direction) \(MkSegment _ i) direction -> MkSegment direction i
{-# INLINE _direction #-}

instance (KnownNat n) => Morphisms (~>) (->) (Segment n) where
  morphism :: (x ~> y) -> Segment n x -> Segment n y
  morphism (OrdArrow x_y) (MkSegment dir i) = MkSegment dir (morphism (OrdArrow (morphism x_y)) i)
  {-# INLINE morphism #-}

segment ::
  (KnownNat n, Ord x) =>
  Direction -> Point n x -> Point n x -> Maybe (Segment n x)
segment dir p q = case compare p q of
  EQ -> nil
  LT -> pure (MkSegment dir (p :||: q))
  GT -> pure (MkSegment (away dir) (q :||: p))
{-# INLINE segment #-}

instance
  (KnownNat n, Ord x, AdditiveGroup x) =>
  HasField "line" (Segment n x) (Line n x)
  where
  getField :: Segment n x -> Line n x
  getField s = case s.direction of
    Toward -> Line s.start (s.end -. s.start)
    Away -> Line s.end (s.start -. s.end)
  {-# INLINE getField #-}

instance
  (KnownNat n, Ord x, AdditiveGroup x) =>
  HasField "ray" (Segment n x) (Ray n x)
  where
  getField :: Segment n x -> Ray n x
  getField s = Ray s.line
  {-# INLINE getField #-}

start :: (KnownNat n, Ord x) => Segment n x -> Point n x
start (Segment s _) = s
{-# INLINE start #-}

midpoint :: (KnownNat n, Ord x, Field x) => Segment n x -> Point n x
midpoint (Segment s e) = lerp (one / (one + one)) s e
{-# INLINE midpoint #-}

end :: (KnownNat n, Ord x) => Segment n x -> Point n x
end (Segment _ e) = e
{-# INLINE end #-}

endpoints :: (KnownNat n, Ord x) => Segment n x -> [Point n x]
endpoints (MkSegment dir (l :--: u)) = case dir of
  Toward -> [l, u]
  Away -> [u, l]
endpoints _ = error "infinite start/end in endpoints"
{-# INLINE endpoints #-}

instance (KnownNat n, Ord x) => Ord (Segment n x) where
  compare :: Segment n x -> Segment n x -> Ordering
  compare (MkSegment d0 (p0 :--: q0)) (MkSegment d1 (p1 :--: q1)) =
    compare p0 p1 <> compare q0 q1 <> compare d1 d0
  compare _ _ = error "infinite start/end in compare"
  {-# INLINE compare #-}

segmentAt ::
  (KnownNat n, Ord x, AdditiveGroup x, Multiplicative x) =>
  Segment n x -> x -> Maybe (Point n x)
segmentAt (Segment s e) x = do
  guard (Meridian x `within` (zero :||: one))
  line <- linePoints s e
  pure (line.at x)
{-# INLINE segmentAt #-}

rightward :: Segment n x -> Segment n x
rightward = _direction .~ Toward
{-# INLINE rightward #-}

upward :: (KnownNat n, n > 1, Ord x) => Segment n x -> Segment n x
upward seg = case seg.interval of
  l :--: u -> case compare l.y u.y of
    GT -> (_direction .~ Away) seg
    _ -> rightward seg
  _ -> error "infinite start/end in upward"
{-# INLINE upward #-}

instance (KnownNat n, Ord x) => HasField "start" (Segment n x) (Point n x) where
  getField :: Segment n x -> Point n x
  getField = start
  {-# INLINE getField #-}
instance (KnownNat n, Ord x) => HasField "end" (Segment n x) (Point n x) where
  getField :: Segment n x -> Point n x
  getField = end
  {-# INLINE getField #-}
instance (KnownNat n, Ord x) => HasField "least" (Segment n x) (Point n x) where
  getField :: Segment n x -> Point n x
  getField seg = case seg.interval of
    l :--: _ -> l
    _ -> error "infinite start/end in least"
  {-# INLINE getField #-}
instance (KnownNat n, Ord x) => HasField "greatest" (Segment n x) (Point n x) where
  getField :: Segment n x -> Point n x
  getField seg = case seg.interval of
    _ :--: u -> u
    _ -> error "infinite start/end in greatest"
  {-# INLINE getField #-}
instance
  (KnownNat n, Ord x, AdditiveGroup x, Multiplicative x) =>
  HasField "atMaybe" (Segment n x) (x -> Maybe (Point n x))
  where
  getField :: Segment n x -> x -> Maybe (Point n x)
  getField = segmentAt
  {-# INLINE getField #-}
instance
  (KnownNat n, Ord x, AdditiveGroup x, Multiplicative x) =>
  HasField "at" (Segment n x) (x -> Point n x)
  where
  getField :: Segment n x -> x -> Point n x
  getField = (fromMaybe (error "Segment.at: off") .) . segmentAt
  {-# INLINE getField #-}
