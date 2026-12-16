import ANNS.ChapterII.FreeExactKernel

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open AlgebraicGeometry Ringed Ringed.Modules Ringed.TensorStalk Ringed.Descent
open Ringed.Descent.Twist Ringed.Descent.Twist.LocalCoordinates
universe u
variable {X : RingedSpace.{u}} {M N : Modules.Mod X}

-- For a single arrow, the locus of invertibility is open.
example (a : M ⟶ N) (h : FiniteLocallyFree M) (k : FiniteLocallyFree N) :
    IsOpen {x : X | Function.Bijective (pointMap x a)} :=
  HomGerm.isOpen_bijective h k a

variable {C : ShortComplex (Modules.Mod X)} (h : C.ShortExact)
    (he : FiniteLocallyFree C.X₂) (hq : FiniteLocallyFree C.X₃)
include h he hq

-- Without local rings one needs freeness of the kernel stalks.
example : FiniteLocallyFree C.X₁ ↔ ∀ x : X,
    Module.Free (X.presheaf.stalk x) (stalk C.X₁ x) :=
  FreeGerms.Sequence.kernel_iff h he hq

example [∀ x : X, IsLocalRing (X.presheaf.stalk x)] :
    FiniteLocallyFree C.X₁ :=
  FreeGerms.Sequence.kernel_locallyFree h he hq
