module

public import ANNS.ChapterII.LogFormRepresentative
public import ANNS.ChapterII.LogFormCoefficient

/-! # ANNS II.3.84 and Exercise II.2, Appendix p.885. A canonical smooth negative logarithmic form and the winding of each loop. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive.LogForm

open OrderedCech.TopologicalComparison OrderedCech.Comparison
open NativeCechForms NativeCechFlat NativeIdentityCanonical NativeIdentityFlat
open BundleConnection.Primal
open scoped ContDiff Manifold Topology
attribute [local instance] OrderedCech.has_ext
variable (E : Type) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {κ : Type} (U : κ → Opens M)
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1

open SmoothExponentialSequence ANNS.AlgebraicTopology Bundle
variable (g : C(M,ℂˣ)) (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (fun x ↦ (g x).val))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

open ManifoldSimplexCurrents CechPeriod SmoothSingular LocalDeRham
open Integral.SimplicialCochains OrderedCech.TopologicalComparison.DegreeOne

/-- A smooth closed 1-form. Its defining equation is independent of all choices of cover. -/
def dlog : ManifoldDeRham.cycles D 1 := (exists_dlog E g hg D).choose

theorem dlog_apply : IsDLog E (fun x ↦ (g x).val) (scalarForm D (dlog E g hg D).val) :=
  (exists_dlog E g hg D).choose_spec.1

theorem dlog_unique (w : ManifoldDeRham.cycles D 1)
    (h : IsDLog E (fun x ↦ (g x).val) (scalarForm D w.val)) :
    w = dlog E g hg D :=
  Subtype.ext (ManifoldExteriorDerivative.scalarForm_injective D
    (IsDLog.unique E _ h (dlog_apply E g hg D)))

def dlogClass : ManifoldDeRham.Cohomology D 1 :=
  ManifoldDeRham.classOf D 1 (dlog E g hg D)

set_option maxRecDepth 3000 in
theorem exercise_II_2_deRham :
    formsToExt E D 1 (dlogClass E g hg D) =
      Sheaf.H.map (coefficient M (fromInteger ℂ 1)) 1 (UnitBoundary.δ g) := by
  unfold dlogClass dlog
  exact (exists_dlog E g hg D).choose_spec.2

theorem dlog_singular :
    ordinaryPeriodCohomology D 1 (dlogClass E g hg D) =
      ordinaryCoefficientMap (simplices M) (fromInteger ℂ 1) 1
        (DegreeOne.comparison M ℤ (UnitBoundary.δ g)) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have h := exercise_II_2_deRham E g hg D
  rw [formsToExt_period] at h
  rw [← (example_3_82_singular D 1).symm_apply_apply
        (ordinaryPeriodCohomology D 1 (dlogClass E g hg D)),h,example_3_82_ext,
    SingularEdge.sheafMap_natural,comparison_all]

theorem exercise_II_2_loop {x : M} (p : Path x x) :
    loopValue p ℂ (ordinaryPeriodCohomology D 1 (dlogClass E g hg D)) =
      -(winding (loopClass (UnitBoundary.normalizedLoop g p)) : ℂ) := by
  rw [dlog_singular,loop_change,UnitBoundary.exercise_II_2_general]
  change (_ : ℤ) • (1 : ℂ) = _
  rw [zsmul_eq_mul,mul_one,LinearMap.id_apply,Int.cast_neg]

end ANNS.ChapterII.Primitive.LogForm
