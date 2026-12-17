module

public import ANNS.ChapterIII.TangentCoordinateFrames
public import ANNS.ChapterIII.ExteriorLowDegree
public import ANNS.ChapterIII.TensorSheaf
public import ANNS.ChapterIII.DeterminantBundle
public import ANNS.ChapterIII.BundleCoherence
public import ANNS.ChapterIII.LineBundleClasses

/-! # ANNS pp.408–409. Holomorphic p-forms, E-valued p-forms and the degree-zero identifications. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace Tangent

variable {A : Atlas X} (h : A.Pure n)

open HolBundle.Presentation

abbrev forms (p : ℕ) : Object A (n.choose p) :=
  Exterior.bundle (cotangent h).data p

abbrev valued (p : ℕ) (E : Object A m) : Object A (n.choose p * m) :=
  Tensor.bundle (forms h p).data E.data

abbrev omega (p : ℕ) := (forms h p).sheaf
abbrev omegaWith (p : ℕ) (E : Object A m) := (valued h p E).sheaf

theorem coherent_forms (p : ℕ) (E : Object A m) :
    Coherence.Coherent (omega h p) ∧ Coherence.Coherent (omegaWith h p E) :=
  ⟨(forms h p).coherent,(valued h p E).coherent⟩

def omegaTensor (p : ℕ) (E : Object A m) :
    (Modules.tensor E.sheaf).obj (omega h p) ≅ omegaWith h p E :=
  Tensor.iso (forms h p).data E.data

def omegaZero : omega h 0 ≅ InternalHom.scalars (InternalHom.space A.functions) :=
  Exterior.zeroSheaf (cotangent h).data

def omegaOne : omega h 1 ≅ (cotangent h).sheaf :=
  (forms h 1).data.sheafIso _ (Exterior.oneIso (cotangent h).data)

def omegaWithZero (E : Object A m) : omegaWith h 0 E ≅ E.sheaf :=
  (omegaTensor h 0 E).symm ≪≫ (Modules.tensor E.sheaf).mapIso (omegaZero h) ≪≫
    swap _ _ ≪≫ (Modules.tensorUnit _).app E.sheaf

def omegaTrivial (p : ℕ) :
    omegaWith h p (Line.trivial A) ≅ omega h p :=
  (omegaTensor h p (Line.trivial A)).symm ≪≫
    (RankDescent.tensorSecond (omega h p)).mapIso (ProductBundle.lineIso A) ≪≫
    (Modules.tensorUnit _).app (omega h p)

end Tangent

end ANNS.ChapterIII.ComplexGeometry
