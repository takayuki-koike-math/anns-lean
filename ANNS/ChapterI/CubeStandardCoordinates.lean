module

public import ANNS.ChapterI.CompactCubeCohomology
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Identifying the recursive cube with the standard coordinate cube

The identification is a continuous linear equivalence of ambient spaces,
and membership is exactly the coordinate inequalities 0 < x_i < 1.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function TopologicalSpace

namespace ANNS.CompactCube

instance modelFiniteDimensional : (n : ℕ) → FiniteDimensional ℝ (Model n)
  | 0 => inferInstanceAs (FiniteDimensional ℝ (Fin 0 → ℝ))
  | n+1 => letI := modelFiniteDimensional n; inferInstanceAs (FiniteDimensional ℝ (ℝ × Model n))

def coordinates : (n : ℕ) → Model n ≃ₗ[ℝ] (Fin n → ℝ)
  | 0 => LinearEquiv.refl ℝ _
  | n+1 => ((LinearEquiv.refl ℝ ℝ).prodCongr (coordinates n)).trans
      (Fin.consLinearEquiv ℝ (fun _ : Fin (n+1) ↦ ℝ))

def coordinateEquiv (n : ℕ) : Model n ≃L[ℝ] (Fin n → ℝ) :=
  (coordinates n).toContinuousLinearEquiv

theorem coordinates_mem : ∀ (n : ℕ) (x : Model n),
    x ∈ domain n ↔ ∀ i,0 < coordinates n x i ∧ coordinates n x i < 1
  | 0,x => by simp [domain]
  | n+1,x => by
    change (0 < x.1 ∧ x.1 < 1) ∧ x.2 ∈ domain n ↔
      ∀ i,0 < Matrix.vecCons x.1 (coordinates n x.2) i ∧ Matrix.vecCons x.1 (coordinates n x.2) i < 1
    rw [coordinates_mem n x.2,Fin.forall_fin_succ]
    rfl

def standardDomain (n : ℕ) : Opens (Fin n → ℝ) :=
  ⟨{x | ∀ i,0 < x i ∧ x i < 1},by
    have h : IsOpen (⋂ i : Fin n,{x : Fin n → ℝ | 0 < x i} ∩ {x : Fin n → ℝ | x i < 1}) :=
      isOpen_iInter_of_finite (fun i : Fin n ↦
      (isOpen_lt (continuous_const : Continuous (fun _ : Fin n → ℝ ↦ (0 : ℝ)))
        (continuous_apply i)).inter (isOpen_lt (continuous_apply i) continuous_const))
    convert h using 1
    ext x
    simp⟩

theorem coordinateEquiv_image (n : ℕ) : coordinateEquiv n '' (domain n : Set (Model n))=
    (standardDomain n : Set (Fin n → ℝ)) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (coordinates_mem n y).mp hy
  · intro hx
    change ∀ i,0 < x i ∧ x i < 1 at hx
    refine ⟨(coordinateEquiv n).symm x,?_,(coordinateEquiv n).apply_symm_apply x⟩
    apply (coordinates_mem n _).mpr
    change ∀ i,0 < coordinateEquiv n ((coordinateEquiv n).symm x) i ∧
      coordinateEquiv n ((coordinateEquiv n).symm x) i < 1
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hx

end ANNS.CompactCube
