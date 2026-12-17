module

public import ANNS.ChapterIII.HartogsWeak
public import ANNS.ChapterIII.FunctionRelations

/-! # ANNS III.1.41 with the hypotheses of III.1.18(i) and (iv) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 525000

namespace ANNS.ChapterIII

open Filter Set Metric
open scoped Topology NNReal Classical

open MeasureTheory LineDeriv WeakWirtinger LocalWeakWirtinger
open scoped ContDiff SchwartzMap

open Hartogs CauchyRiemann ANNS.ChapterIII.PowerSeries


open TopologicalSpace Holomorphic
variable {n : ℕ} {I : Type} [Fintype I] (Ω : Opens (Fin n → ℂ))
  (f : I → (Fin n → ℂ) → ℂ)

/-- Oka I for a finite list of functions, assumed only separately holomorphic. -/
theorem theorem_1_41_separate (hf : ∀ i, Separate (Ω : Set _) (f i)) (p : Ω) :
    RelationFamily (D := Ω) f (fun i ↦ (hf i).analytic Ω.isOpen) p :=
  theorem_1_41_functions Ω f (fun i ↦ (separate_iff_differentiable Ω.isOpen).mp (hf i)) p

/-- For weak solutions first take the representatives of III.1.19. Relations are
computed from their germs, without evaluating an a.e. class at a point. -/
theorem theorem_1_41_weak
    (hf : ∀ i, WeakSolution (coords n ⁻¹' (Ω : Set _)) (f i ∘ coords n)) :
    ∃ (g : I → (Fin n → ℂ) → ℂ) (hg : ∀ i, Separate (Ω : Set _) (g i)),
      (∀ i, aeOn (Ω : Set _) (g i) (f i)) ∧
      ∀ p : Ω, RelationFamily (D := Ω) g (fun i ↦ (hg i).analytic Ω.isOpen) p := by
  choose g hg he _ using fun i ↦ (remark_1_19 Ω.isOpen).mp (hf i)
  exact ⟨g,hg,he,theorem_1_41_separate Ω g hg⟩

end ANNS.ChapterIII
