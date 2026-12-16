import ANNS.ChapterII.PullbackHomRankOne
import ANNS.ChapterII.StalkBasisFree

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open AlgebraicGeometry Ringed Ringed.Modules Ringed.InternalHom
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y) (M N : Modules.Mod Y)

-- No local freeness or flatness is needed for these two isomorphisms of Hom sets
-- and sheaves respectively.
example : Modules.tensor M ⊣ InternalHom.functor M :=
  TensorHom.adjunction M

example : (inverse f).obj ((Modules.tensor N).obj M) ≅
    (Modules.tensor ((inverse f).obj N)).obj ((inverse f).obj M) :=
  PullbackTensor.iso f M N

-- Only the source of the internal Hom has to be finite locally free.
example (h : FiniteLocallyFree M) :
    (inverse f).obj (homSheaf M N) ≅ homSheaf ((inverse f).obj M) ((inverse f).obj N) :=
  PullbackHom.iso f h N

example (h : FiniteLocallyFree M) :
    (inverse f).obj (dual M) ≅ dual ((inverse f).obj M) :=
  PullbackHom.dualIso f h

attribute [local instance] PullbackStalk.inverse_zero

-- A locally free quotient guarantees exactness even for a non-flat morphism.
example {C : ShortComplex (Modules.Mod Y)} (h : C.ShortExact) (hq : LocallyFree C.X₃) :
    (C.map (inverse f)).ShortExact :=
  PullbackStalk.short_pullback f h (StalkBasis.flat hq)

example (h : Modules.Flat M) : Modules.Flat ((inverse f).obj M) :=
  PullbackStalk.flat_pullback f h
