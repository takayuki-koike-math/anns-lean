module

public import ANNSUedaBridge.FrameOnto

/-! # ANNS IV.8.7. Choosing compatible lifts through a prescribed jet. -/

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

namespace Line.GlobalJet
variable {m n k : ℕ} {J : Type} {Ω : Set X}

/-- Build compatible jets through an arbitrary prescribed term of the tower. -/
theorem onto_completion (hs : ∀ n,Surjective (down C (Nat.le_succ n))) (m : ℕ) :
    Surjective (project (E := ℂ × ℂ) C ⊤ m) := by
  intro u
  let T (n : ℕ) := {a : Space C n // ∀ h : n ≤ m,a = down C h u}
  have step (n : ℕ) (a : T n) : ∃ b : T (n+1),down C (Nat.le_succ n) b.val = a.val := by
    by_cases h : n+1 ≤ m
    · refine ⟨⟨down C h u,fun _ => rfl⟩,?_⟩
      exact (down_comp (Nat.le_succ n) h u).trans
        (a.property ((Nat.le_succ n).trans h)).symm
    obtain ⟨b,hb⟩ := hs n a.val
    exact ⟨⟨b,fun g => False.elim (h g)⟩,hb⟩
  let t : ∀ n, T n := Nat.rec ⟨down C (Nat.zero_le m) u,fun _ => rfl⟩
    (fun n a => (step n a).choose)
  have ht (n : ℕ) : down C (Nat.le_succ n) (t (n+1)).val = (t n).val :=
    (step n (t n)).choose_spec
  have hc (k n : ℕ) (h : k ≤ n) : down C h (t n).val = (t k).val := by
    induction h with
    | refl => exact truncate_refl C _ _ _
    | @step n h ih => rw [← down_comp h (Nat.le_succ n),ht,ih]
  exact ⟨⟨fun n => (t n).val,hc⟩,((t m).property le_rfl).trans (truncate_refl _ _ _ _)⟩

end Line.GlobalJet

end
end ANNS.ChapterIV.SmoothCurve
