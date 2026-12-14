module

public import ANNS.ChapterI.SmoothSingularImageCompact
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The zero-simplex has unit volume and its integral is evaluation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set MeasureTheory

namespace ANNS.SimplexCurrents

theorem simplex_zero_univ : simplex 0=univ := by
  ext x
  simp [simplex]

def zeroPoint : simplex 0 := ⟨default,by simp [simplex]⟩

theorem zero_dimensional_volume_univ : volume (univ : Set (Fin 0 → ℝ))=1 := by
  have he : (univ : Set (Fin 0 → ℝ))=Set.pi univ (fun _ : Fin 0 ↦ (univ : Set ℝ)) := by simp
  rw [he,volume_pi_pi]
  simp

theorem zero_simplex_integral (f : (Fin 0 → ℝ) → ℂ) : (∫ x in simplex 0,f x)=f default := by
  rw [simplex_zero_univ,setIntegral_univ,integral_unique]
  simp only [Measure.real,zero_dimensional_volume_univ,ENNReal.toReal_one,one_smul]
  exact congrArg f (Subsingleton.elim _ _)

end ANNS.SimplexCurrents
