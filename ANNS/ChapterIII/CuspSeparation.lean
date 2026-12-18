module

public import ANNS.ChapterIII.CuspTriplePoint

/-! # ANNS III.2.73. The three intersection points on the last exceptional curve, with disjoint proper transforms. -/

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

namespace Cusp

open PlaneCusp Panel Principal Cartier Cartier.Pullback LocalEquation Fractions Twist
open ANNS.ChapterIII.VanishingOrder
open scoped ENat

attribute [local instance] Center.separated Center.countable

abbrev q₀ := A₂.first.origin
abbrev q₁ := A₂.first.loc ![0,1]
abbrev qInf := A₂.second.origin

theorem one_in_second : q₁ = A₂.second.loc ![1,0] := by
  simpa only [inv_one,zero_mul] using A₂.overlap 0 1 one_ne_zero

theorem different : q₀ ≠ q₁ ∧ q₁ ≠ qInf ∧ q₀ ≠ qInf := A₂.three

theorem meet_zero (p : A₂.center.space) : p ∈ E₂.val ∧ p ∈ E₃.val ↔ p = q₀ := by
  constructor
  · rintro ⟨hp,he⟩
    rcases A₂.fiber he with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact congrArg A₂.first.loc (pair_ext ((A₂.first_exc z).mp he)
        ((first_chart z).2.1.mp hp))
    exact ((second_chart z).1 hp).elim
  rintro rfl
  exact ⟨(first_chart 0).2.1.mpr rfl,(A₂.first_exc 0).mpr rfl⟩

theorem meet_infty (p : A₂.center.space) : p ∈ E₁.val ∧ p ∈ E₃.val ↔ p = qInf := by
  constructor
  · rintro ⟨hp,he⟩
    rcases A₂.fiber he with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact ((first_chart z).1 hp).elim
    exact congrArg A₂.second.loc (pair_ext ((second_chart z).2.1.mp hp)
      ((A₂.second_exc z).mp he))
  rintro rfl
  exact ⟨(second_chart 0).2.1.mpr rfl,(A₂.second_exc 0).mpr rfl⟩

theorem meet_one (p : A₂.center.space) : p ∈ C₃.val ∧ p ∈ E₃.val ↔ p = q₁ := by
  constructor
  · rintro ⟨hp,he⟩
    rcases A₂.fiber he with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact congrArg A₂.first.loc (pair_ext ((A₂.first_exc z).mp he)
        ((first_chart z).2.2.1.mp hp))
    rw [one_in_second]
    exact congrArg A₂.second.loc (pair_ext ((second_chart z).2.2.1.mp hp)
      ((A₂.second_exc z).mp he))
  rintro rfl
  exact ⟨(first_chart _).2.2.1.mpr rfl,(A₂.first_exc _).mpr rfl⟩

theorem disjoint₁₂ : Disjoint E₁.val E₂.val := by
  apply Set.disjoint_left.mpr
  intro p h₁ h₂
  have he : p ∈ E₃.val := (first_trace_meet _).mp
    ⟨lift_mem A₂ E₁₂ h₁,lift_mem A₂ A₁.exc h₂⟩
  exact different.2.2 (((meet_zero p).mp ⟨h₂,he⟩).symm.trans ((meet_infty p).mp ⟨h₁,he⟩))

theorem disjoint₁ : Disjoint E₁.val C₃.val := by
  apply Set.disjoint_left.mpr
  intro p h₁ hc
  have he : p ∈ E₃.val := (old_meet _).mp
    ⟨lift_mem A₂ E₁₂ h₁,lift_mem A₂ C₂ hc⟩
  exact different.2.1 (((meet_one p).mp ⟨hc,he⟩).symm.trans ((meet_infty p).mp ⟨h₁,he⟩))

theorem disjoint₂ : Disjoint E₂.val C₃.val := by
  apply Set.disjoint_left.mpr
  intro p h₂ hc
  have he : p ∈ E₃.val := (c₂_meet _).mp
    ⟨lift_mem A₂ C₂ hc,lift_mem A₂ A₁.exc h₂⟩
  exact different.1 (((meet_zero p).mp ⟨h₂,he⟩).symm.trans ((meet_one p).mp ⟨hc,he⟩))

end Cusp

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
