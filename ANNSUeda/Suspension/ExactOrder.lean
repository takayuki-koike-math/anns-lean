module

public import ANNSUeda.Suspension.ParallelSection

/-! # ANNS IV.7. Exact order in the ordinary Picard group and size of normal monodromy. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open SmoothCurve Ueda
open Ueda.Manuscript (surfaceCartanCore_from_anns)

theorem power_iff (hu : ‖S.μ‖ = 1) (m : ℕ) :
    NormalPower S.smooth S.compact m ↔ S.μ ^ m = 1 := by
  refine ⟨?_,S.power hu⟩
  intro h
  have ht := ((S.order hu).power_iff S.smooth S.compact m).mp h
  rw [System.normalCocycle,map_inv,inv_pow,inv_eq_one] at ht
  obtain ⟨u,he⟩ := Flat.torsion_gauge _ (S.system hu).center m ht
  apply weight_root (u := u)
  intro a b x ha hb
  let y : ↥((S.system hu).patches a ∩ (S.system hu).patches b) := ⟨x,ha,hb⟩
  have he'' := congrArg (fun c : Circle => (c:ℂ)) (div_eq_iff_eq_mul.mp (he a b y).symm)
  rw [Circle.coe_mul,Circle.coe_pow,S.center_value hu a b y] at he''
  exact he''

theorem finite_order_iff (hu : ‖S.μ‖ = 1) :
    Torsion S.smooth S.compact ↔ IsOfFinOrder S.μ := by
  rw [torsion_iff,isOfFinOrder_iff_pow_eq_one]
  exact exists_congr fun m => and_congr_right fun _ => S.power_iff hu m

theorem exponent_eq (hu : ‖S.μ‖ = 1) :
    exponent S.smooth S.compact = orderOf S.μ := by
  let _ := (Pic S.center).group
  exact Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one ((S.power_iff hu _).mpr (pow_orderOf_eq_one _)))
    (orderOf_dvd_of_pow_eq_one ((S.power_iff hu _).mp (pow_orderOf_eq_one _)))

theorem monodromy_card (hu : ‖S.μ‖ = 1) (x : S.center) :
    Nat.card ((S.system hu).monodromy x).range = orderOf S.μ :=
  ((S.order hu).exponent_eq S.smooth S.compact S.connected x).symm.trans (S.exponent_eq hu)

theorem monodromy_finite_iff (hu : ‖S.μ‖ = 1) (x : S.center) :
    Finite ((S.system hu).monodromy x).range ↔ IsOfFinOrder S.μ :=
  ((S.order hu).monodromy_iff S.smooth S.compact S.connected x).symm.trans
    (S.finite_order_iff hu)

end Data

end
end ANNS.ChapterIV.Suspension
