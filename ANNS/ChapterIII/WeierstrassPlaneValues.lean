module

public import ANNS.ChapterIII.WeierstrassPlaneUniqueness

/-! # ANNS v1.2 p.516. The affine image is the Weierstrass equation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5200
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open Filter Set
open scoped Topology PeriodPair Classical
namespace ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane

variable (L : PeriodPair) {x y z : ℂ}


/-- Extend the reciprocal by its removable value at every lattice point. -/
def inverseOffset (a z : ℂ) : ℂ := if z ∈ L.lattice then 0 else (℘[L] z - a)⁻¹

theorem offset_periodic (a z : ℂ) (p : L.lattice) :
    inverseOffset L a (z+p) = inverseOffset L a z := by
  have e : z + p.val ∈ L.lattice ↔ z ∈ L.lattice :=
    L.lattice.toAddSubgroup.add_mem_cancel_right p.property
  simp only [inverseOffset,e,L.weierstrassP_add_coe]

theorem offset_regular_zero (a : ℂ) : AnalyticAt ℂ (inverseOffset L a) 0 := by
  have h : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2 / (X₀ L z - a * z ^ 2)) 0 :=
    (analyticAt_id.pow 2).div ((X₀_analytic L).sub
      (analyticAt_const.mul (analyticAt_id.pow 2))) (by simp [X₀_zero])
  apply h.congr
  filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds (0:ℂ)] with z hz
  by_cases h0 : z = 0
  · subst z
    simp [inverseOffset]
  have hw : z ∉ L.lattice := fun hh ↦ hz ⟨hh,h0⟩
  rw [inverseOffset,ite_eq_right hw,X₀_eq L h0,show z ^ 2 * ℘[L] z - a * z ^ 2 =
    z ^ 2 * (℘[L] z - a) by ring]
  rw [div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 h0),one_mul]

theorem offset_regular (a : ℂ) (ha : ∀ z, z ∉ L.lattice → ℘[L] z ≠ a) (z : ℂ) :
    AnalyticAt ℂ (inverseOffset L a) z := by
  by_cases hz : z ∈ L.lattice
  · have h := offset_regular_zero L a
    rw [← sub_self z] at h
    apply (h.comp (f := fun w : ℂ ↦ w - z) (analyticAt_id.sub analyticAt_const)).congr
    filter_upwards with w
    exact (show inverseOffset L a (w-z) = inverseOffset L a w from by
      simpa using (offset_periodic L a (w-z) ⟨z,hz⟩).symm)
  have h : AnalyticAt ℂ (fun w ↦ (℘[L] w - a)⁻¹) z :=
    ((L.analyticOnNhd_weierstrassP _ hz).sub analyticAt_const).inv (sub_ne_zero.mpr (ha z hz))
  apply h.congr
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
  exact (ite_eq_right (show w ∉ L.lattice from hw)).symm

theorem takes_value (a : ℂ) : ∃ z : ℂ, z ∉ L.lattice ∧ ℘[L] z = a := by
  by_contra! h
  have hg : Differentiable ℂ (inverseOffset L a) :=
    fun z ↦ (offset_regular L a h z).differentiableAt
  have hc := IsZLattice.isCompact_range_of_periodic L.lattice _ hg.continuous
    (fun z p hp ↦ offset_periodic L a z ⟨p,hp⟩)
  have ht := hg.apply_eq_apply_of_bounded hc.isBounded (L.ω₁ / 2) 0
  rw [inverseOffset,ite_eq_right L.ω₁_div_two_notMem_lattice,inverseOffset,ite_eq_left (zero_mem _)] at ht
  exact inv_ne_zero (sub_ne_zero.mpr (h _ L.ω₁_div_two_notMem_lattice)) ht

theorem on_cubic (a b : ℂ) :
    (∃ z : ℂ, z ∉ L.lattice ∧ ℘[L] z = a ∧ ℘'[L] z = b) ↔
      b ^ 2 = 4 * a ^ 3 - L.g₂ * a - L.g₃ := by
  constructor
  · rintro ⟨z,hz,rfl,rfl⟩
    exact L.derivWeierstrassP_sq z hz
  intro hb
  obtain ⟨z,hz,rfl⟩ := takes_value L a
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hb.trans (L.derivWeierstrassP_sq z hz).symm) with e|e
  · exact ⟨z,hz,rfl,e.symm⟩
  · exact ⟨-z,fun h ↦ hz (neg_mem_iff.mp h),L.weierstrassP_neg z,
      (L.derivWeierstrassP_neg z).trans e.symm⟩

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
