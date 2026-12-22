module

public import ANNSUedaBridge.GlobalRestriction

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Truncation of global sections is detected by finitely many homogeneous parts -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
open JetSystem
open scoped ANNS.ChapterIV.SmoothCurve.Line.GlobalJet
namespace GlobalSections

variable {d : Dilation C} (s : d.Split)

def homogeneous (d : Dilation C) (n : ℕ) : Along C →+ Along C :=
  (convergent C).applyHom (convergent C) (fun p => d.coefficient p n)
    (d.coefficient_regular n) ⊤

theorem homogeneous_at (n : ℕ) (x : Along C) (p : C) :
    atPoint p (homogeneous d n x) = d.coefficient p n (atPoint p x) := rfl

include s in
theorem detection (n : ℕ) (x : Along C) :
    restrictJet C n x = 0 ↔ ∀ i,i ≤ n → homogeneous d i x = 0 := by
  constructor
  · intro e i hi
    apply GlobalSections.ext
    intro p
    have a := congrArg (Line.GlobalJet.ev p n) e
    rw [restrictJet_ev,map_zero] at a
    have m : atPoint p x ∈ ideal C p.val ^ (n+1) := Ideal.Quotient.eq_zero_iff_mem.mp a
    rw [homogeneous_at,map_zero]
    exact s.weight_kills p i _ (Ideal.pow_le_pow_right (Nat.succ_le_succ hi) m)
  intro e
  apply Line.GlobalJet.ext
  intro p
  rw [restrictJet_ev,map_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have a := s.expansion_mod p n (atPoint p x)
  have z : ∑ i ∈ Finset.range (n+1),d.coefficient p i (atPoint p x) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [← homogeneous_at,e i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),map_zero]
  rwa [z,sub_zero] at a

end GlobalSections
end
end ANNS.ChapterIV.JetTopology
