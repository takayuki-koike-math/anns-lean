module

public import ANNS.ChapterII.CompactFrechetLocal
public import ANNS.ChapterII.CompactFrechetIso

/-! # II.3.118. Comparison for the sequence obtained in one open neighborhood -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}
open ANNS.NonnegativeCohomology


namespace Sequence

variable {Z : Set X} {F : AbSheaf X} [SectionSpaces F]

theorem remark_3_118_local_comparison [T2Space X]
    (W : Opens X) [MetrizableSpace W] [LocallyCompactSpace W]
    (hw : Z ⊆ (W : Set X)) (hZ : IsCompact Z) (hl : Along.definition_3_111 Z F) :
    ∃ (D : ℕ → Along.Stage Z F) (hs : ∀ m, Along.Smaller (D (m+1)) (D m)),
      Along.CoverCofinal D ∧ Antitone (fun i ↦ (D i).area) ∧
      (∀ V : Opens X, Z ⊆ (V : Set X) → ∃ i, (D i).area ≤ V) ∧
      ∀ q, Function.Bijective (toCenter D hs q) := by
  obtain ⟨D,hs,hc⟩ := Along.remark_3_118_local W hw hZ hl
  exact ⟨D,hs,hc,antitone_nat_of_succ_le (fun i ↦ Along.smaller_le (hs i)),hc.area,
    fun q ↦ center_bijective D hs q hZ hc⟩

end Sequence

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
