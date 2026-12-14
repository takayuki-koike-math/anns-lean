module

public import ANNS.ChapterI.MetricSpray

/-! # I.8.3–6. Torsion freeness, metric compatibility and uniqueness of the coordinate connection -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.NormalGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


namespace MetricData

variable {m : MetricData E} {x : E}

theorem derivative_pair {c v w : ℝ → E} {a : ℝ} {dc dv dw : E}
    (hx : c a ∈ m.domain) (hc : HasDerivAt c dc a) (hv : HasDerivAt v dv a)
    (hw : HasDerivAt w dw a) :
    HasDerivAt (fun t ↦ m.g (c t) (v t) (w t))
      (fderiv ℝ m.g (c a) dc (v a) (w a)+m.g (c a) dv (w a)+m.g (c a) (v a) dw) a := by
  have hd := ((smooth_at hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a hc
  simpa only [comp_apply,add_apply] using (hd.clm_apply hv).clm_apply hw

theorem line_deriv (x u : E) : HasDerivAt (fun t : ℝ ↦ x+t • u) u 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x

theorem derivative_constant (hx : x ∈ m.domain) (u v w : E) :
    HasDerivAt (fun t : ℝ ↦ m.g (x+t • u) v w) (fderiv ℝ m.g x u v w) 0 := by
  simpa using derivative_pair (m:=m) (by simpa using hx)
    (line_deriv x u) (hasDerivAt_const (0:ℝ) v) (hasDerivAt_const (0:ℝ) w)

theorem derivative_symm (hx : x ∈ m.domain) (u v w : E) :
    fderiv ℝ m.g x u v w=fderiv ℝ m.g x u w v := by
  apply (derivative_constant hx u v w).unique
  apply (derivative_constant hx u w v).congr_of_eventuallyEq
  filter_upwards [(line_deriv x u).continuousAt.preimage_mem_nhds
    (m.isOpen.mem_nhds (by simpa using hx))] with t ht
  exact m.symmetric _ ht _ _

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem eq_of_metric (hx : x ∈ m.domain) {v w : E}
    (h : ∀ u : E, m.g x v u=m.g x w u) : v=w :=
  injective hx (ContinuousLinearMap.ext h)

theorem torsion_free (hx : x ∈ m.domain) (v w : E) : m.gamma x v w=m.gamma x w v := by
  apply eq_of_metric hx
  intro u
  rw [m.gamma_koszul hx,m.gamma_koszul hx,derivative_symm hx u v w]
  ring

theorem compatible (hx : x ∈ m.domain) (u v w : E) :
    fderiv ℝ m.g x u v w=m.g x (m.gamma x u v) w+m.g x v (m.gamma x u w) := by
  rw [m.symmetric _ hx v,m.gamma_koszul hx,m.gamma_koszul hx,
    derivative_symm hx u w v]
  ring

theorem add_left (hx : x ∈ m.domain) (u v w : E) :
    m.gamma x (u+v) w=m.gamma x u w+m.gamma x v w := by
  apply eq_of_metric hx
  intro y
  rw [map_add (m.g x),add_apply,m.gamma_koszul hx,
    m.gamma_koszul hx,m.gamma_koszul hx]
  simp only [map_add,add_apply]
  ring

theorem smul_left (hx : x ∈ m.domain) (u w : E) (c : ℝ) :
    m.gamma x (c • u) w=c • m.gamma x u w := by
  apply eq_of_metric hx
  intro y
  rw [map_smul (m.g x),smul_apply,m.gamma_koszul hx,m.gamma_koszul hx]
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

theorem unique_connection (hx : x ∈ m.domain) (G : E → E → E)
    (hs : ∀ v w, G v w=G w v)
    (hc : ∀ u v w, fderiv ℝ m.g x u v w=m.g x (G u v) w+m.g x v (G u w)) :
    G=m.gamma x := by
  funext v w
  apply eq_of_metric hx
  intro y
  rw [m.gamma_koszul hx,hc,hc,hc,hs w v,hs y v,hs y w,
    m.symmetric _ hx w (G v y)]
  ring

end MetricData

end ANNS.NormalGeometry
