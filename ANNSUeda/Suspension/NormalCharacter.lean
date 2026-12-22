module

public import ANNSUeda.Suspension.FirstOrder
public import ANNSUeda.Theorem813

/-! # ANNS IV.7. Identification of the normal line and its finite powers. -/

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

/-- The coordinate cocycle acts on a conormal frame.
The dual action on a normal frame uses its inverse. -/
theorem normal_class (hu : ‖S.μ‖ = 1) :
    normal S.smooth S.compact =
      (Pic S.center).flat ℂ (S.system hu).domain (S.system hu).isOpen (S.system hu).covers
        (Flat.classOf _ (S.system hu).normalCocycle) :=
  System.normal_eq S.smooth S.compact _ (S.order hu)

theorem unitary (hu : ‖S.μ‖ = 1) : Unitary S.smooth S.compact :=
  (S.order hu).unitary S.smooth S.compact

theorem center_value (hu : ‖S.μ‖ = 1) (a b : ℂ)
    (x : ↥((S.system hu).patches a ∩ (S.system hu).patches b)) :
    ((S.system hu).center.val a b x : ℂ) =
      S.factor (S.chart a x.val.val) (S.chart b x.val.val) := rfl

theorem power (hu : ‖S.μ‖ = 1) {m : ℕ} (h : S.μ ^ m = 1) :
    NormalPower S.smooth S.compact m := by
  rw [(S.order hu).power_iff S.smooth S.compact,← map_pow]
  have e : (S.system hu).center ^ m = 1 := by
    apply Subtype.ext
    funext a b
    apply LocallyConstant.ext
    intro x
    apply Subtype.ext
    simp only [Subgroup.coe_pow, Pi.pow_apply, LocallyConstant.pow_apply, Circle.coe_pow,
      Subgroup.coe_one, Pi.one_apply, LocallyConstant.one_apply, Circle.coe_one]
    rw [S.center_value hu a b x]
    exact S.factor_root h _ _
  rw [System.normalCocycle,inv_pow,e,inv_one,map_one]

theorem torsion {m : ℕ} (hm : 0 < m) (h : S.μ ^ m = 1) :
    Torsion S.smooth S.compact :=
  (torsion_iff S.smooth S.compact).mpr ⟨m,hm,S.power (S.root_unit hm h) h⟩

theorem finite_iff_no_linear {m : ℕ} (hm : 0 < m) (h : S.μ ^ m = 1) :
    (∃ n, FiniteType S.center n) ↔ ¬ (S.system (S.root_unit hm h)).Linearizes :=
  finite_type_iff_no_linearization S.smooth S.compact S.connected (S.order _)
    (torsion_criterion S.smooth S.compact S.connected _ (S.torsion hm h))

end Data

end
end ANNS.ChapterIV.Suspension
