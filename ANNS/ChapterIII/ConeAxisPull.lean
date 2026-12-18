module

public import ANNS.ChapterIII.ConeDivisorGerms
public import ANNS.ChapterIII.ConeAntiInvariant
public import ANNS.ChapterIII.AxisIdeal
public import ANNS.ChapterIII.DivisorPullOpen
public import ANNS.ChapterIII.DivisorPunctureUnique

/-! # ANNS III.2.68. The local transverse equation pulls back to one copy of the first coordinate axis -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

open AnalyticGeometry.Cartier AnalyticGeometry.Cartier.Pullback AnalyticGeometry.Cartier.Puncture

theorem above_line (w : H 2) : π w ∈ line ↔ w 0 = 0 := by
  rw [on_line,point_pi]
  change w 0 ^ 2 = 0 ↔ _
  exact ⟨fun h ↦ eq_zero_of_pow_eq_zero h,fun h ↦ by rw [h]; ring⟩

theorem axis_pull (w : H 2) (hw : w ≠ 0) :
    Carries (sharp coverMap w) (transverse (π w)) (positive (param_regular w 0)) := by
  by_cases hs : w 0 = 0
  · have ht : w 1 ≠ 0 := by
      intro h
      apply hw
      funext i
      fin_cases i
      · exact hs
      · exact h
    rw [along _ ((above_line w).mpr hs)]
    let r := full w (regular_germ (π w) 2)
    have e := pos_eq r (mul_mem (param_regular w 0) (param_regular w 1)) (z_mul w)
    rw [positive_mul (param_regular w 0) (param_regular w 1),
      unit_class _ (Node.parameter_unit 1 w ht)] at e
    rw [← e.trans (mul_one (positive (param_regular w 0)))]
    exact Carries.of_positive _ r
  rw [away _ (mt (above_line w).mp hs),unit_class _ (Node.parameter_unit 0 w hs)]
  exact Carries.one _

variable {Ω : Opens X.space}

/-- Equality of the equation classes with those of mD on the punctured neighborhood. -/
def Represents (d : Section X Ω) (m : ℤ) : Prop :=
  ∀ p : Ω, p.val ≠ vertex → d.val p = transverse p.val ^ m

def axisSection (Ω : Opens P.space) : Section P Ω :=
  restrict le_top (principal P ⊤ (liftUnit (PlaneCusp.axis_regular 0)))

theorem axis_value {V : Opens P.space} (p : V) :
    (axisSection V).val p = positive (param_regular p.val 0) :=
  class_lift (PlaneCusp.axis_regular 0) ⟨p.val,trivial⟩

theorem forced_axis {d : Section X Ω} (hd : Represents d 1) :
    full.sections d = axisSection (pre coverMap Ω) := by
  have hdim : 1 < localDim P (0 : H 2) := by rw [plane_dimension]; norm_num
  apply compare_sections Node.A.manifold hdim
  intro p hp
  rw [axis_value]
  have he := full.evaluate d p
  have hv := hd (above coverMap p) (mt (pi_zero p.val).mp hp)
  rw [hv,zpow_one] at he
  exact he.unique (axis_pull _ hp)

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
