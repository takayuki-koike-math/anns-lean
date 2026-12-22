module

public import ANNS.ChapterIII.FrameDeterminant
public import ANNS.ChapterIII.TopCoefficient
public import ANNS.ChapterIII.FieldType

/-! # ANNS III.2.96. Realizing the degree d part of the complex exterior algebra by continuous alternating real maps -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

abbrev Alt (n d : ℕ) := H n [⋀^Fin d]→L[ℝ] ℂ

def continuousDet (u : Fin d → Letters n) : Alt n d where
  toAlternatingMap := determinant u
  cont := by
    change Continuous (fun v ↦ determinant u v)
    simp_rw [determinant_eq,evaluate_det]
    apply Continuous.matrix_det
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      (evalReal (u j)).continuous_of_finiteDimensional.comp (continuous_apply i)

theorem realize_word (d : ℕ) (u : Fin k → Letters n) :
    ∃ f : Alt n d,∀ v, f v = evaluate v (ιMulti ℂ k u) := by
  by_cases h : k = d
  · subst k
    exact ⟨continuousDet u,determinant_eq u⟩
  exact ⟨0,fun v ↦ (evaluate_other v u h).symm⟩

theorem realize_exists (d : ℕ) (w : Alg n) : ∃ f : Alt n d,∀ v, f v = evaluate v w := by
  refine exterior_induction (fun t ↦ ∃ f : Alt n d,∀ v, f v = evaluate v t) ?_ ?_ ?_ ?_ w
  · intro i j J K
    rw [monomial,word,word,ιMulti_mul_ιMulti]
    exact realize_word d _
  · exact ⟨0,fun v ↦ (map_zero (evaluate v)).symm⟩
  · rintro u t ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨f+g,fun v ↦ by rw [map_add,← hf,← hg]; rfl⟩
  · rintro r t ⟨f,hf⟩
    exact ⟨r • f,fun v ↦ by rw [map_smul,← hf]; rfl⟩

def realize (d : ℕ) : Alg n →ₗ[ℂ] Alt n d where
  toFun w := (realize_exists d w).choose
  map_add' u w := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [(realize_exists _ _).choose_spec,map_add]
    exact congrArg₂ (·+·) ((realize_exists d u).choose_spec v).symm
      ((realize_exists d w).choose_spec v).symm
  map_smul' r u := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [(realize_exists _ _).choose_spec,map_smul]
    exact congrArg (r • ·) ((realize_exists d u).choose_spec v).symm

theorem realize_apply (w : Alg n) (v : Fin d → H n) :
    realize d w v = evaluate v w := (realize_exists d w).choose_spec v

end ANNS.ChapterIII.Bidegree.Frame
