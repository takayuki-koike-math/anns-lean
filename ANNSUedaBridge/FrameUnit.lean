module

public import ANNSUedaBridge.FrameCompletion

/-! # ANNS IV.8.7. A lift of a finite unit is automatically a formal unit. -/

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

theorem unit_completion (m : ℕ) (s : Completion (E := ℂ × ℂ) C ⊤) :
    IsUnit (project C ⊤ m s) ↔ IsUnit s := by
  refine ⟨fun h => ?_,fun h => h.map _⟩
  have h0 : IsUnit (project C ⊤ 0 s) :=
    (project_compatible C ⊤ s (Nat.zero_le m)) ▸
      h.map (truncate C (Nat.zero_le m) ⊤)
  have hn (n : ℕ) : IsUnit (project C ⊤ n s) := by
    apply (unit_down (Nat.zero_le n) _).mp
    exact (project_compatible C ⊤ s (Nat.zero_le n)).symm ▸ h0
  let u n := (hn n).unit
  have hi (i j : ℕ) (e : i ≤ j) :
      truncate C e ⊤ (↑((u j)⁻¹) : Space C j) = (↑((u i)⁻¹) : Space C i) := by
    have he : Units.map (truncate (E := ℂ × ℂ) C e ⊤).toMonoidHom (u j) = u i :=
      Units.ext (project_compatible C ⊤ s e)
    exact congrArg Units.val (congrArg Inv.inv he)
  exact (Units.mkOfMulEqOne s (⟨fun n => (↑((u n)⁻¹) : Space C n),hi⟩ : Completion (E := ℂ × ℂ) C ⊤)
    (Subtype.ext (funext (fun n => Units.mul_inv (u n))))).isUnit

def completionUnits (C : Set X) (n : ℕ) :
    (Completion (E := ℂ × ℂ) C ⊤)ˣ →* (Space C n)ˣ :=
  Units.map (project C ⊤ n).toMonoidHom

theorem unit_completion_surj (hs : ∀ n,Surjective (down C (Nat.le_succ n))) (m : ℕ) :
    Surjective (completionUnits C m) := by
  intro u
  obtain ⟨s,he⟩ := onto_completion hs m u.val
  have hu := (unit_completion m s).mp (he.symm ▸ u.isUnit)
  exact ⟨hu.unit,Units.ext he⟩

end Line.GlobalJet

end
end ANNS.ChapterIV.SmoothCurve
