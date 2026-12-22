module

public import ANNS.ChapterIII.CoherentSectionSystem
public import ANNS.ChapterIII.OkaAnalyticSpace

/-! # ANNS III.2.166. The quotient topology on the actual modules of sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1210000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentSections

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open scoped Oka.Grauert.Cut.Charts ANNS.ChapterIII.SectionTopology
variable {M N : SheafOfModules.{0} (structureSheaf R)} {U V : Opens R.space}
variable (h : IsComplexSpace R) (m : Coherent M) (n : Coherent N)

/-- The coefficients come from the structure map of the original ringed space. -/
abbrev complex (M : SheafOfModules.{0} (structureSheaf R)) (U : Opens R.space) :
    Module ℂ (Sec M U) :=
  Module.compHom _ ((Oka.Transfer.ρ (structureSheaf R) (le_top (a := U))).comp R.scalar)

abbrev real (M : SheafOfModules.{0} (structureSheaf R)) (U : Opens R.space) :
    Module ℝ (Sec M U) :=
  Module.compHom _ (((Oka.Transfer.ρ (structureSheaf R) (le_top (a := U))).comp R.scalar).comp
    Complex.ofRealHom)

abbrev LocalModel (M : SheafOfModules.{0} (structureSheaf R)) (U : Opens R.space) :=
  SectionTopology.Presentation (X := OkaSpace.analytic h) M U

abbrev PatchCover (M : SheafOfModules.{0} (structureSheaf R)) (U : Opens R.space) :=
  SectionTopology.Cover (X := OkaSpace.analytic h) M U

def system : SectionTopology.System (X := OkaSpace.analytic h) M :=
  SectionTopology.system ((coherent_iff_oka M).mp m)

abbrev topology (U : Opens R.space) : TopologicalSpace (Sec M U) :=
  (system h m).topology U

abbrev metric (U : Opens R.space) : MetricSpace (Sec M U) :=
  (system h m).metric U

theorem frechet (U : Opens R.space) :
    let _ := complex M U
    let _ := real M U
    let _ := metric h m U
    IsUniformAddGroup (Sec M U) ∧ CompleteSpace (Sec M U) ∧
    SecondCountableTopology (Sec M U) ∧ ContinuousSMul ℝ (Sec M U) ∧
    ContinuousSMul ℂ (Sec M U) ∧ LocallyConvexSpace ℝ (Sec M U) ∧
    PolynormableSpace ℂ (Sec M U) :=
  (system h m).properties U

theorem coefficient_embedding (U : Opens R.space) (i : (system h m U).I) :
    let C := ((system h m U).model i).source
    Topology.IsClosedEmbedding (Oka.Grauert.Montel.samples C.P.A C.D) :=
  SectionTopology.coefficient_embedding (X := OkaSpace.analytic h)
    ((coherent_iff_oka M).mp m) U i

theorem independent (D : PatchCover h M U) :
    let _ := real M U
    topology h m U = D.H.t :=
  (system h m).agrees D

theorem quotient (P : LocalModel h M U) :
    let _ := topology h m U
    Topology.IsQuotientMap P.project :=
  (system h m).isQuotient P

theorem continuous_restriction (i : V ≤ U) :
    let _ := topology h m U
    let _ := topology h m V
    Continuous (Oka.Transfer.rst M i) :=
  (system h m).continuous_res i

theorem continuous_morphism (v : M ⟶ N) (U : Opens R.space) :
    let _ := topology h m U
    let _ := topology h n U
    Continuous (Oka.Transfer.action v U) :=
  (system h m).continuous_action (system h n) v U

theorem compact_restriction (i : V ≤ U) (c : IsCompact (closure (V : Set R.space)))
    (k : closure (V : Set R.space) ⊆ U) :
    let _ := topology h m U
    let _ := topology h m V
    IsCompactOperator (Oka.Transfer.rst M i) :=
  (system h m).compact_res ((coherent_iff_oka M).mp m) i c k

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentSections


