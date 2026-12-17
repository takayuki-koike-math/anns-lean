module

public import ANNS.ChapterIII.NewCoordinates
public import ANNS.ChapterIII.KahlerCondition
public import ANNS.ChapterIII.NormalCharts

/-! # ANNS III.2.6. Transfer of normalized coefficient functions to actual charts -/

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

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace Fundamental

open Atlas Atlas.Pure
variable {A : Atlas X} (h : A.Pure n) {c d : OpenPartialHomeomorph X (H n)} {z : H n} {x : X}

variable {h}

variable {φ : OpenPartialHomeomorph (H n) (H n)}

theorem change_germ {F G : H n → H n} (a : H n → Mat n) (he : F =ᶠ[𝓝 z] G) :
    pullMetric a F =ᶠ[𝓝 z] pullMetric a G := by
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  have hf : F =ᶠ[𝓝 y] G := hy
  rw [pullMetric,pullMetric,jacobian,jacobian,hf.eq_of_nhds,hf.fderiv_eq]

theorem Metric.recenter (a : Metric h) (hc : A.Admits ⟨n,c⟩) (hx : x ∈ c.source)
    (hf : AnalyticOnNhd ℂ φ φ.source) (hg : AnalyticOnNhd ℂ φ.symm φ.target)
    (h0 : 0 ∈ φ.source) (he : φ 0 = c x) :
    ∃ d : OpenPartialHomeomorph X (H n), A.Admits ⟨n,d⟩ ∧ x ∈ d.source ∧ d x = 0 ∧
      h.matrixIn a.val d =ᶠ[𝓝 0] pullMetric (h.matrixIn a.val c) φ := by
  obtain ⟨hd,hd0,ht⟩ := Atlas.recenter hx h0 he
  have ha := hc.post (φ := φ.symm) hg hf
  refine ⟨c.trans φ.symm,ha,hd,hd0,?_⟩
  have hs := h.matrix_near a.val ha hc (at_point hd hx)
  rw [hd0] at hs
  exact hs.trans (change_germ _ ht)

theorem Metric.unit_chart (a : Metric h) (p : X) :
    ∃ c : OpenPartialHomeomorph X (H n), A.Admits ⟨n,c⟩ ∧ p ∈ c.source ∧ c p = 0 ∧
      h.matrixIn a.val c 0 = 1 := by
  obtain ⟨P,⟨U,rfl⟩,hu⟩ := formula_97 (a.property.1 p)
  have hr := affine_biholomorphic (h.coord p p) U.inv_val
  obtain ⟨d,hd,hp,h0,hg⟩ := a.recenter (φ := hr.homeo) (h.admitted p) (h.mem p)
    hr.forward hr.backward (mem_univ _) (affine_at_zero _ _)
  refine ⟨d,hd,hp,h0,?_⟩
  rw [hg.eq_of_nhds]
  change pullMetric _ (affine _ U.val) _ = _
  rw [pullMetric,affine_at_zero,h.matrix_self,affine_jacobian]
  exact hu

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
