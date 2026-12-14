module

public import ANNS.ChapterI.ManifoldScalarCoordinates

/-! # Intrinsic exterior differentiation of actual scalar tangent forms

The local formula is transported by the actual chart derivative. Its equality
on overlaps follows from the proved exterior-derivative pullback theorem.
This module concerns sections and their smooth coordinates; continuity on the
global section Fréchet/LF spaces is a separate step.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace ANNS.ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {p : ℕ}

def inChart (c : OpenPartialHomeomorph M E) (η : Section (E := E) (M := M) p) :
    Section (E := E) (M := M) (p+1) := fun x ↦
  (extDeriv (coordinate c η) (c x)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c x)

theorem coordinate_inChart (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (η : Section (E := E) (M := M) p) {y : E} (hy : y ∈ c.target) :
    coordinate c (inChart c η) y=extDeriv (coordinate c η) y := by
  ext v
  simp only [coordinate,inChart,ContinuousAlternatingMap.compContinuousLinearMap_apply,c.right_inv hy]
  apply congrArg (extDeriv (coordinate c η) y)
  funext i
  exact congrArg (fun L ↦ L (v i)) ((ChartTangentMaps.chart_mdifferentiable c hc).comp_symm_deriv hy)

theorem chart_derivative_transition (c d : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    {x : M} (hx : x ∈ c.source) (hxd : x ∈ d.source) (v : TangentSpace 𝓘(ℝ,E) x) :
    fderiv ℝ (c.symm.trans d) (c x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c x v)=
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) d x v := by
  let e := c.symm.trans d
  have hecx : c x ∈ e.source := ⟨c.map_source hx,by
    change c.symm (c x) ∈ d.source
    rw [c.left_inv hx]
    exact hxd⟩
  have he : DifferentiableAt ℝ e (c x) :=
    ((SmoothChartLocalLp.transition_smooth c d hc hd).differentiableOn (by simp)).differentiableAt
      (e.open_source.mem_nhds hecx)
  have H := mfderiv_comp x he.mdifferentiableAt
    ((ChartTangentMaps.chart_mdifferentiable c hc).mdifferentiableAt hx)
  have heq : e ∘ c =ᶠ[𝓝 x] d := by
    filter_upwards [c.open_source.mem_nhds hx] with z hz
    change d (c.symm (c z))=d z
    rw [c.left_inv hz]
  rw [heq.mfderiv_eq] at H
  have Hv := congrArg (fun L ↦ L v) H
  rw [mfderiv_eq_fderiv] at Hv
  exact Hv.symm

theorem inChart_eq (c d : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (η : Section (E := E) (M := M) p) {x : M} (hx : x ∈ c.source) (hxd : x ∈ d.source)
    (hη : DifferentiableAt ℝ (coordinate d η) (d x)) :
    inChart c η x=inChart d η x := by
  have hecx : c x ∈ (c.symm.trans d).source :=
    ⟨c.map_source hx,by
      change c.symm (c x) ∈ d.source
      rw [c.left_inv hx]
      exact hxd⟩
  have heval : c.symm.trans d (c x)=d x := by
    change d (c.symm (c x))=d x
    rw [c.left_inv hx]
  have H := extDeriv_coordinate_transition c d hc hd η hecx (heval ▸ hη)
  rw [heval] at H
  ext v
  simp only [inChart,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [H]
  apply congrArg (extDeriv (coordinate d η) (d x))
  funext i
  exact chart_derivative_transition c d hc hd hx hxd (v i)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

def d (η : Section (E := E) (M := M) p) : Section (E := E) (M := M) (p+1) :=
  fun x ↦ inChart (A.chart (A.modelCover.covers x).choose) η x

theorem d_eq_inChart (η : Section (E := E) (M := M) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target)
    (j : A.Index) {x : M} (hx : x ∈ (A.chart j).source) :
    d A η x=inChart (A.chart j) η x :=
  inChart_eq _ _ (A.modelCover.chart_smooth _) (A.modelCover.chart_smooth j) η
    (A.modelCover.covers x).choose_spec hx
    (((hη j).differentiableOn (by simp)).differentiableAt
      ((A.chart j).open_target.mem_nhds ((A.chart j).map_source hx)))

theorem coordinate_d (η : Section (E := E) (M := M) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target)
    (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    coordinate (A.chart j) (d A η) y=extDeriv (coordinate (A.chart j) η) y := by
  have hd := coordinate_inChart (A.chart j) (A.modelCover.chart_smooth j) η hy
  unfold coordinate at hd ⊢
  rw [d_eq_inChart A η hη j ((A.chart j).map_target hy)]
  exact hd

theorem d_coordinate_smooth (η : Section (E := E) (M := M) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target)
    (j : A.Index) : ContDiffOn ℝ ∞ (coordinate (A.chart j) (d A η)) (A.chart j).target :=
  (ExteriorDerivative.contDiffOn_extDeriv E ℂ p (A.chart j).open_target (hη j)).congr
    (fun _ hy ↦ coordinate_d A η hη j hy)

theorem d_square (η : Section (E := E) (M := M) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target) :
    d A (d A η)=0 := by
  funext x
  let j := (A.modelCover.covers x).choose
  have hx : x ∈ (A.chart j).source := (A.modelCover.covers x).choose_spec
  rw [d_eq_inChart A (d A η) (d_coordinate_smooth A η hη) j hx]
  have heq : coordinate (A.chart j) (d A η) =ᶠ[𝓝 (A.chart j x)]
      extDeriv (coordinate (A.chart j) η) := by
    filter_upwards [(A.chart j).open_target.mem_nhds ((A.chart j).map_source hx)] with y hy
    exact coordinate_d A η hη j hy
  have hzero := extDeriv_extDeriv_apply
    ((hη j).contDiffAt ((A.chart j).open_target.mem_nhds ((A.chart j).map_source hx))) (by simp)
  ext v
  change extDeriv (coordinate (A.chart j) (d A η)) (A.chart j x) _=0
  rw [heq.extDeriv_eq,hzero]
  rfl

end ANNS.ManifoldExteriorDerivative
