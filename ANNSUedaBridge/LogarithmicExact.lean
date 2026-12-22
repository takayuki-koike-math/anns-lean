module

public import ANNSUedaBridge.LogarithmicLifts

/-! # ANNS IV.6.10. Vanishing of a fixed obstruction and lifting to the next power. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient
namespace Logarithmic
variable {m n : ℕ} {U : Opens C} {a : ∀ p : U, Stalk p.val.val} {I : Type} {T : I → Opens C}

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem quotient_kernel {p : C} {t : Stalk p.val} :
    projection n p t = 0 ↔ t ∈ ideal C p.val ^ (n+1) :=
  Ideal.Quotient.eq_zero_iff_mem

theorem power_kernel : (power C n).pred a ↔
    (convergent C).pred a ∧ ∀ p : U, projection n p.val (a p) = 0 := by
  rw [power_iff]
  simp only [quotient_kernel]

theorem next_kernel : (power C (n+1)).pred a ↔
    (power C n).pred a ∧ ∀ p : U, projection (n+1) p.val (a p) = 0 := by
  rw [power_kernel (n := n+1)]
  exact ⟨fun h => ⟨forget_next _ (power_kernel.mpr h),h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

theorem restriction_zero (x : (convergent C).HOne) :
    restriction C n x = 0 ↔ ∃ y,includeH C n y = x :=
  Coeff.zero_iff_lift (P := convergent C) (Q := jets C n) (R := power C n)
    (projection n) (projects n) (forget_power n) power_kernel (lift_jets C n) x

theorem obstruction_zero (x : (power C n).HOne) :
    obstruction C n x = 0 ↔ ∃ y,down C n y = x :=
  Coeff.zero_iff_lift (P := power C n) (Q := degree C n) (R := power C (n+1))
    (projection (n+1)) (leads n) (forget_next n) next_kernel (lift_layer C n) x

theorem include_down (x : (power C (n+1)).HOne) :
    includeH C n (down C n x) = includeH C (n+1) x := by
  obtain ⟨I,T,c,rfl⟩ := Cycle.represents x
  let b : Cycle (power C n) T :=
    ⟨c.total,c.val,fun i j => forget_next _ (c.regular i j),c.add⟩
  let d : Cycle (convergent C) T :=
    ⟨c.total,c.val,fun i j => (c.regular i j).1,c.add⟩
  have e : down C n c.cohomology = b.cohomology :=
    Coeff.inclusion_class (forget_next n) c b (fun _ _ _ _ _ => rfl)
  rw [e]
  exact (Coeff.inclusion_class (forget_power n) b d (fun _ _ _ _ _ => rfl)).trans
    (Coeff.inclusion_class (forget_power (n+1)) c d (fun _ _ _ _ _ => rfl)).symm

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
