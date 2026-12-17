module

public import ANNS.ChapterIII.OmegaDolbeault
public import ANNS.ChapterIII.HolomorphicSectionIso

/-! # ANNS III.2.18. The kernel for the scalar-valued sheaf and agreement with the module convention. -/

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
open scoped Bundle CousinData.Vector TensorProduct

namespace Tangent

open HolBundle.Presentation Bidegree Bidegree.WithFrame
variable {A : Atlas X} (h : A.Pure n) {x : X} {p r : ℕ}

open ANNS.ChapterII.Ringed.Descent.Frame

abbrev scalarForms (A : Atlas X) (p q : ℕ) := (Line.trivial A).data.formSheaf p q

abbrev scalarDbar (A : Atlas X) (p q : ℕ) := (Line.trivial A).data.dolbeault p q

variable (p : ℕ)

def scalarOmegaKernel : (forms h p).data.sectionSheaf ≅ kernel (scalarDbar A p 0) :=
  (forms h p).data.sectionIso _ (omegaTrivial h p).symm ≪≫
    omegaKernelIso h p (Line.trivial A)

def scalarSections (U : Opens X) :
    sec (omega h p) U ≃+ (Line.trivial A).data.Kernel U p :=
  (RankDescent.localIso (omegaTrivial h p).symm U).toAddEquiv.trans
    (omegaSections h p (Line.trivial A) U)

theorem scalarSections_restrict {T U : Opens X} (k : T ≤ U) (s : sec (omega h p) U) :
    (scalarSections h p T ((forms h p).data.predicate.restrict k s)).val =
      (Line.trivial A).data.restrictForm p 0 k (scalarSections h p U s).val := by
  refine Eq.trans (congrArg (fun u ↦ (omegaSections h p (Line.trivial A) T u).val)
    (PresheafOfModules.naturality_apply (omegaTrivial h p).inv.val (homOfLE k).op s)) ?_
  exact omegaSections_restrict h p (Line.trivial A) k _

end Tangent


end ANNS.ChapterIII.ComplexGeometry
