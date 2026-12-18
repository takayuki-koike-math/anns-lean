module

public import ANNS.ChapterIII.FatPointIncidence
public import ANNS.ChapterIII.ChartCoefficients

/-! # ANNS III.2.74. The ideal defines the divisor E₁′ + 2 E₂, with the multiplicities read on the first chart. -/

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

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace FatPoint

open PlaneCusp Panel PlanePair Principal Cartier Cartier.Pullback LocalEquation Fractions Twist Crossings
open ANNS.ChapterIII.VanishingOrder
open scoped ENat nonZeroDivisors

attribute [local instance] Center.separated Center.countable

abbrev weighted := single E₁ + (2 : ℤ) • single E₂

theorem chart_regular : Regular plane (x₀ ^ 2 * y₀) :=
  regular_mul (global_pow (axis_regular 0) 2) (axis_regular 1)

theorem chart_divisor : Principal.divisor Node.A.manifold (liftUnit chart_regular) =
    (2 : ℕ) • single (axisPrime 0) + single (axisPrime 1) := by
  rw [show liftUnit chart_regular = _ from lift_product
    (global_pow (axis_regular 0) 2) (axis_regular 1),lift_pow (axis_regular 0),divisor_mul,divisor_pow,
    divisor_axis,divisor_axis]

variable {D : Cartier.Divisor Q.up.object}

theorem weights (hd : DefinesIdeal I₂ D) :
    (toWeil Q.smooth D).val E₁ = 1 ∧ (toWeil Q.smooth D).val E₂ = 2 := by
  have h := read_chart Q.first.incl Q.smooth Node.A.manifold hd chart_regular second_left
  rw [h (axisPrime 1) E₁ (Set.ext fun z ↦ (old z).1),
    h (axisPrime 0) E₂ (Set.ext Q.first_exc),chart_divisor]
  change (2 : ℕ) • (single (axisPrime 0)).val (axisPrime 1) +
    (single (axisPrime 1)).val (axisPrime 1) = 1 ∧
    (2 : ℕ) • (single (axisPrime 0)).val (axisPrime 0) +
      (single (axisPrime 1)).val (axisPrime 0) = 2
  norm_num [single_apply,PlaneCusp.distinct,PlaneCusp.distinct.symm]

theorem support_divisor (hd : DefinesIdeal I₂ D) : Weil.support (toWeil Q.smooth D) = S := by
  rw [← hd.support Q.smooth,I₂,extend_support,support_I]
  rfl

theorem contributes (hd : DefinesIdeal I₂ D) {B : Weil.Component Q.up.object}
    (hb : (toWeil Q.smooth D).val B ≠ 0) : B = E₁ ∨ B = E₂ := by
  have hc := (component_iff Q.smooth ((effective_compare Q.smooth D).mp hd.choose)
    (A := B.val)).mpr ⟨B,hb,rfl⟩
  rw [support_divisor hd,support] at hc
  rcases hc.1.2.1.2 _ _ E₁.property.1 E₂.property.1 hc.1.2.2 with h|h
  · exact Or.inl (Subtype.ext (Set.Subset.antisymm h
      (hc.2 ⟨E₁.property.1,E₁.property.2.1,subset_union_left⟩ h)))
  exact Or.inr (Subtype.ext (Set.Subset.antisymm h
    (hc.2 ⟨E₂.property.1,E₂.property.2.1,subset_union_right⟩ h)))

theorem divisor_eq (hd : DefinesIdeal I₂ D) : toWeil Q.smooth D = weighted := by
  apply Weil.ext
  intro B
  change _ = (single E₁).val B + (2 : ℤ) • (single E₂).val B
  by_cases h : B = E₁
  · subst B
    simp [single_apply,distinct,(weights hd).1]
  by_cases e : B = E₂
  · subst B
    simp [single_apply,distinct.symm,(weights hd).2]
  have hz := not_not.mp (mt (contributes hd (B := B)) (not_or.mpr ⟨h,e⟩))
  simp [single_apply,h,e,hz]

end FatPoint

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
