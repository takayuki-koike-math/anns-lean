module

public import ANNS.ChapterIII.CupEuclideanRetractDerivative
public import ANNS.ChapterIII.CupLocalParameters

/-! # Retracting affine simplices into a single display

The ambient vertices need not lie in the embedded manifold. The affine
parameter and the retraction are fixed even before choosing a chart.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
namespace ANNS.ChapterIII.IntersectionCup.SmoothRetract
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Dolbeault.ScalarForms ChartedSubdivision
open ANNS.SmallSingular (singular)

variable {p n : ℕ} {E : Type} [NormedAddCommGroup E]

section Affine
variable [NormedSpace ℝ E]

def blend (v : Fin (p+1) → E) (x : ModelSpace p) : E :=
  ∑ i, barycentric p x i • v i

def blendLinear (v : Fin (p+1) → E) : ModelSpace p →L[ℝ] E :=
  ∑ i : Fin p, (ContinuousLinearMap.proj i : ModelSpace p →L[ℝ] ℝ).smulRight (v i.succ - v 0)

theorem blendLinear_apply (v : Fin (p+1) → E) (t : ModelSpace p) :
    blendLinear v t = ∑ i : Fin p, t i • (v i.succ - v 0) := by
  simp [blendLinear]

theorem blend_affine (v : Fin (p+1) → E) :
    blend v = fun x => v 0 + blendLinear v x := by
  funext x
  rw [blend, Fin.sum_univ_succ, blendLinear_apply]
  change (1 - ∑ i, x i) • v 0 + (∑ i : Fin p, x i • v i.succ) = _
  simp only [sub_smul, one_smul, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
  abel

theorem contDiff_blend (v : Fin (p+1) → E) : ContDiff ℝ ∞ (blend v) := by
  rw [blend_affine]
  exact contDiff_const.add (blendLinear v).contDiff

theorem fderiv_blend (v : Fin (p+1) → E) (x : ModelSpace p) :
    fderiv ℝ (blend v) x = blendLinear v := by
  rw [blend_affine]
  exact ((blendLinear v).hasFDerivAt.const_add (v 0)).fderiv

theorem fderiv_blend_apply (v : Fin (p+1) → E) (x t : ModelSpace p) :
    fderiv ℝ (blend v) x t = ∑ i : Fin p, t i • (v i.succ - v 0) := by
  rw [fderiv_blend, blendLinear_apply]

theorem blend_vertex (v : Fin (p+1) → E) (i : Fin (p+1)) :
    blend v (SimplexCurrents.vertex p i).val = v i := by
  unfold blend
  simp only [← toStandard_weights, toStandard_vertex]
  simp [Finsupp.single_apply]

theorem blend_face (v : Fin (p+2) → E) (i : Fin (p+2)) (x : ModelSpace p) :
    blend v (face p i x) = blend (v ∘ i.succAbove) x := by
  rw [blend, barycentric_face, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_smul,
    zero_add, blend, comp_apply]

theorem blend_mem {s : Set E} (hs : Convex ℝ s) {v : Fin (p+1) → E}
    (hv : ∀ i, v i ∈ s) {x : ModelSpace p} (hx : x ∈ simplex p) : blend v x ∈ s :=
  hs.sum_mem (fun i _ => GeometricIteration.nonneg hx i) (barycentric_sum p x)
    (fun i _ => hv i)

theorem blend_mem_ball {y : E} {r : ℝ} {v : Fin (p+1) → E}
    (hv : ∀ i, v i ∈ Metric.ball y r) {x : ModelSpace p} (hx : x ∈ simplex p) :
    blend v x ∈ Metric.ball y r :=
  blend_mem (convex_ball y r) hv hx

end Affine

variable {M : TopCat.{0}} {A : Atlas M} {b : A.Pure n}
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (R : SmoothRetract b E)

def param (v : Fin (p+1) → E) : ModelSpace p → M := R.ret ∘ blend v

def Good (v : Fin (p+1) → E) : Prop :=
  ∃ a : (line A).Display, ∀ x ∈ simplex p, blend v x ∈ R.domain ∧ R.param v x ∈ a.base

theorem param_vertex (v : Fin (p+1) → E) (i : Fin (p+1)) :
    R.param v (SimplexCurrents.vertex p i).val = R.ret (v i) :=
  congrArg R.ret (blend_vertex v i)

theorem param_face (v : Fin (p+2) → E) (i : Fin (p+2)) (x : ModelSpace p) :
    R.param v (face p i x) = R.param (v ∘ i.succAbove) x :=
  congrArg R.ret (blend_face v i x)

theorem good_face {v : Fin (p+2) → E} (hv : R.Good v) (i : Fin (p+2)) :
    R.Good (v ∘ i.succAbove) := by
  obtain ⟨a,ha⟩ := hv
  refine ⟨a, fun x hx => ?_⟩
  rw [← blend_face, ← R.param_face]
  exact ha _ (face_mem p i hx)

theorem near_param {v : Fin (p+1) → E} (a : (line A).Display)
    (h : ∀ x ∈ simplex p, blend v x ∈ R.domain ∧ R.param v x ∈ a.base) :
    Near (a.e ∘ R.param v) a.domain := by
  refine ⟨_, (R.isOpen_chart a).preimage (contDiff_blend v).continuous, fun _ hx => h _ hx,
    (R.chart_ret a).comp (contDiff_blend v).contDiffOn (mapsTo_preimage _ _), ?_⟩
  intro x hx
  exact a.to_domain hx.2

theorem good_of_ball {v : Fin (p+1) → E} {y : E} {r : ℝ} (a : (line A).Display)
    (hy : Metric.ball y r ⊆ R.domain ∩ R.ret ⁻¹' (a.base : Set M))
    (hv : ∀ i, v i ∈ Metric.ball y r) : R.Good v :=
  ⟨a, fun _ hx => hy (blend_mem_ball hv hx)⟩

theorem continuousOn_param {v : Fin (p+1) → E} (hv : R.Good v) :
    ContinuousOn (R.param v) (simplex p) := by
  obtain ⟨a,ha⟩ := hv
  exact R.continuousOn_ret.comp (contDiff_blend v).continuous.continuousOn (fun _ hx => (ha _ hx).1)

theorem signed_param {v : Fin (p+1) → E} {o : ℤ} (a : (line A).Display)
    (h : ∀ x ∈ simplex p, blend v x ∈ R.domain ∧ R.param v x ∈ a.base)
    (ho : Oriented (a.e ∘ R.param v) o) :
    TopParameters.Signed A (R.param v) o :=
  ⟨a, fun _ hx => (h _ hx).2, R.near_param a h, ho⟩

/-- An admissible singular simplex, independent of a choice of witnessing display. -/
def simplexOf (v : Fin (p+1) → E) (hv : R.Good v) : (Space A) _⦋p⦌ := by
  let σ : (singular M) _⦋p⦌ :=
    ULift.up (TopCat.ofHom ⟨fun x => R.param v (fromStandard p x.down).val,
      (continuousOn_iff_continuous_domRestrict.mp (R.continuousOn_param hv)).comp
        ((continuous_fromStandard p).comp continuous_uliftDown)⟩)
  refine ⟨σ,?_⟩
  obtain ⟨a,ha⟩ := hv
  exact ⟨a,a.e ∘ R.param v,R.near_param a ha,fun x =>
    (a.e.left_inv (a.source (ha _ (fromStandard p x.down).property).2)).symm⟩

theorem simplexOf_apply {v : Fin (p+1) → E} (hv : R.Good v)
    (x : SimplexCategory.toTop.{0}.obj ⦋p⦌) :
    (R.simplexOf v hv).val.down.hom x = R.param v (fromStandard p x.down).val := rfl

theorem simplexOf_eqOn {v : Fin (p+1) → E} (hv : R.Good v) :
    EqOn ((diagram A).param (R.simplexOf v hv)) (R.param v) (simplex p) := by
  intro x hx
  refine (param_eq _ ⟨x,hx⟩).trans ?_
  change R.param v (fromStandard p (toStandard p ⟨x,hx⟩)).val = _
  rw [fromStandard_toStandard]

theorem simplexOf_face {v : Fin (p+2) → E} (hv : R.Good v) (i : Fin (p+2)) :
    (Space A).δ i (R.simplexOf v hv) =
      R.simplexOf (v ∘ i.succAbove) (R.good_face hv i) := by
  apply Subtype.ext
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  change R.param v (fromStandard (p+1) (x.down.map i.succAbove)).val =
    R.param (v ∘ i.succAbove) (fromStandard p x.down).val
  rw [fromStandard_face, R.param_face]

theorem simplexOf_eq_signed {v : Fin (p+1) → E} (hv : R.Good v) {o : ℤ}
    (h : TopParameters.Signed A (R.param v) o) :
    R.simplexOf v hv = TopParameters.simplexOf h := rfl

end ANNS.ChapterIII.IntersectionCup.SmoothRetract
