module

public import ANNS.ChapterIII.PerezDisplacementWinding
public import ANNS.ChapterIII.CircleGlue

/-! # ANNS v1.2, III.3.27. Irrational rotation excludes a fixed point of every positive iterate on the rim -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez.Periodic

variable {g : Circle ≃ₜ Circle} {G : ℂ → ℂ} {θ : ℝ} {q : ℕ}

theorem free_iterates (hg : PreservesUnitOrientation g) (hi : Irrational θ)
    (hrot : unitRotationNumber hg = (θ : AddCircle (1:ℝ))) (hq : 0 < q)
    (z : Circle) : (g^[q]) z ≠ z := by
  intro he
  obtain ⟨a,ha⟩ := (lemma_3_2_unit_periodic hg).mp ⟨q,hq,z,he⟩
  rw [hrot] at ha
  have hz : ((θ - (a:ℝ) : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub,ha,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp hz
  simp only [zsmul_eq_mul,mul_one] at hk
  apply hi
  refine ⟨a + k,?_⟩
  push_cast
  linarith

theorem circle_iterate (hG : Collar.Extends g G) (q : ℕ) (z : Circle) :
    G^[q] (z:ℂ) = ((g^[q] z : Circle):ℂ) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [iterate_succ_apply',iterate_succ_apply' g,ih,hG.agrees]

theorem circle_analytic (hG : Collar.Extends g G) (q : ℕ) (z : Circle) :
    AnalyticAt ℂ (G^[q]) (z:ℂ) := by
  induction q with
  | zero => exact analyticAt_id
  | succ q ih =>
    rw [iterate_succ']
    apply AnalyticAt.comp _ ih
    rw [circle_iterate hG]
    exact hG.hol _

theorem circle_side (hG : Collar.Extends g G) (hg : PreservesUnitOrientation g)
    (hi : Irrational θ) (hrot : unitRotationNumber hg = (θ : AddCircle (1:ℝ)))
    (hq : 0 < q) (z : Circle) : (G^[q] (z:ℂ) / z).re < 1 := by
  rw [circle_iterate hG]
  apply re_lt_one
  · rw [norm_div,Circle.norm_coe,Circle.norm_coe,div_one]
  intro h
  apply free_iterates hg hi hrot hq z
  exact Subtype.ext ((div_eq_one_iff_eq (Circle.coe_ne_zero z)).mp h)

end ANNS.ChapterIII.Dynamics.Perez.Periodic
