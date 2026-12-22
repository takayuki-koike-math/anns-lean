module

public import ANNS.ChapterIII.FatPointTransforms
public import ANNS.ChapterIII.PanelIncidence

/-! # ANNS III.2.74. The second centre is exactly the nonprincipal locus. The radical becomes invertible one step earlier. -/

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

theorem first_principal_iff (p : P.center.space) :
    (I₁.atPoint p).IsPrincipal ↔ p ≠ Q.origin := by
  refine ⟨fun h e ↦ not_principal (e ▸ h),fun h ↦ ?_⟩
  by_cases he : p ∈ P.exc.val
  · have hf : ∃ w, P.first.loc w = p := by
      rcases P.fiber he with h|⟨z,rfl⟩
      · exact h
      apply P.recover
      intro hx
      exact h (congrArg Q.loc (pair_ext hx ((P.second_exc z).mp he)))
    obtain ⟨w,rfl⟩ := hf
    apply (principal_open (I := I₁) P.first.incl w).mp
    rw [first_left]
    exact singleton_principal _ _
  rw [I₁.off_support (by rw [I₁,extend_support,support_I]; exact he)]
  exact ⟨⟨1,Ideal.span_singleton_one.symm⟩⟩

theorem first_fails : ¬Modules.Invertible I₁.asModule := by
  intro h
  obtain ⟨a,_,ha⟩ := (invertible_iff_local.mp h).germs Q.origin
  exact not_principal ⟨⟨a,ha⟩⟩

theorem reduced_invertible : Modules.Invertible J₁.asModule := by
  apply invertible_of_principal_stalks P.smooth (extend_finite P.down coherent_J.1)
  · rw [extend_support,support_J]
    exact P.modification.dense
  intro p
  rcases P.charts (q := p) (mem_univ _) with ⟨w,rfl⟩|⟨w,rfl⟩
  · apply (principal_open (I := J₁) P.first.incl w).mp
    rw [reduced_left]
    exact singleton_principal _ _
  apply (principal_open (I := J₁) Q.incl w).mp
  rw [reduced_right]
  exact singleton_principal _ _

theorem second_invertible : Modules.Invertible I₂.asModule := by
  apply invertible_of_principal_stalks Q.smooth (extend_finite π coherent_I.1)
  · rw [extend_support,support_I]
    exact modification.dense
  intro p
  by_cases he : p ∈ Q.exc.val
  · rcases Q.fiber he with ⟨w,rfl⟩|⟨w,rfl⟩
    · apply (principal_open (I := I₂) Q.first.incl w).mp
      rw [second_left]
      exact singleton_principal _ _
    apply (principal_open (I := I₂) Q.second.incl w).mp
    rw [second_right]
    exact singleton_principal _ _
  rw [π,extend_comp]
  exact principal_extended Q.down p ((first_principal_iff _).mpr he)

end FatPoint

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
