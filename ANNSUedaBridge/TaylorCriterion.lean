module

public import ANNSUedaBridge.TaylorModes
public import ANNSUedaBridge.KernelIntersection

/-! # ANNS IV.3.4. Criterion for vanishing on a thickening -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}


open Homogeneous
namespace Dilation
variable (d : Dilation C)
variable {p : C} {W : Set X} {f g : X → ℂ}

namespace Split
variable {d} (s : d.Split)

include s

theorem sum_zero_iff (x : (convergent C).HOne) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1),d.mode k x) = 0 ↔ restriction C n x = 0 := by
  rw [← s.partial_sum]
  constructor
  · intro h
    exact (s.restrict_extend n _).symm.trans ((congrArg (restriction C n) h).trans (map_zero _))
  · intro h
    rw [h,map_zero]

/-- No cancellation between different nonnegative weights in the finite
quotient. This statement uses the sheaf cohomology groups, with their natural Taylor maps. -/
theorem truncation_iff (x : (convergent C).HOne) (n : ℕ) :
    restriction C n x = 0 ↔ ∀ k ≤ n,d.mode k x = 0 := by
  constructor
  · intro h k hk
    have h₁ := (s.sum_zero_iff x k).mpr (lower_restriction x hk h)
    cases k with
    | zero => simpa using h₁
    | succ k =>
      have h₂ := (s.sum_zero_iff x k).mpr
        (lower_restriction x ((Nat.le_succ k).trans hk) h)
      rwa [Finset.sum_range_succ,h₂,zero_add] at h₁
  intro e
  exact (s.sum_zero_iff x n).mp
    (Finset.sum_eq_zero (fun k hk => e k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))

theorem all_iff (x : (convergent C).HOne) :
    x ∈ Kfor C ↔ ∀ k,d.mode k x = 0 :=
  ⟨fun u k => (s.truncation_iff x k).mp ((mem_Kfor x).mp u k) _ le_rfl,
    fun u => (mem_Kfor x).mpr fun n => (s.truncation_iff x n).mpr fun k _ => u k⟩

end Split
end Dilation
end
end ANNS.ChapterIV.JetTopology
