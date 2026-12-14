module

public import ANNS.ChapterI.SimplexSlantedReparametrization
public import ANNS.ChapterI.BoxBoundaryCurrents
public import ANNS.ChapterI.AlternatingAffineBoundary

/-! # Actual affine faces and their oriented derivative frames -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.SimplexCurrents
open BoxFormStokes

theorem upperFace_mem (n : ℕ) (i : Fin (n+1)) {y : Fin n → ℝ} (hy : y ∈ simplex n) :
    upperFace n i y ∈ simplex (n+1) :=
  (mem_simplex_insertNth n i _ y).mpr ⟨hy,height_nonneg n hy,le_rfl⟩

theorem lowerFace_mem (n : ℕ) (i : Fin (n+1)) {y : Fin n → ℝ} (hy : y ∈ simplex n) :
    i.insertNth (α := fun _ ↦ ℝ) 0 y ∈ simplex (n+1) :=
  (mem_simplex_insertNth n i 0 y).mpr ⟨hy,le_rfl,height_nonneg n hy⟩

theorem slantedFace_mem (n : ℕ) {y : Fin n → ℝ} (hy : y ∈ simplex n) :
    slantedFace n y ∈ simplex (n+1) := by
  rw [← upperFace_zero]
  exact upperFace_mem n 0 hy

theorem continuous_upperFace (n : ℕ) (i : Fin (n+1)) : Continuous (upperFace n i) := by
  apply continuous_pi
  intro j
  induction j using i.succAboveCases with
  | x =>
    change Continuous (fun y : Fin n → ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) (height n y) y i)
    simp only [Fin.insertNth_apply_same]
    unfold height
    fun_prop
  | p j => simpa only [upperFace,Fin.insertNth_apply_succAbove] using (continuous_apply j : Continuous (fun y : Fin n → ℝ ↦ y j))

def slantedLinear (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.cons (-(∑ j,ContinuousLinearMap.proj j))
    (fun j ↦ ContinuousLinearMap.proj j))

theorem slantedLinear_apply (n : ℕ) (y : Fin n → ℝ) :
    slantedLinear n y=Fin.cons (-(∑ j,y j)) y := by
  funext j
  cases j using Fin.cases <;> simp [slantedLinear]

theorem slantedFace_affine (n : ℕ) :
    slantedFace n=(fun y ↦ Pi.single 0 1+slantedLinear n y) := by
  funext y j
  rw [slantedLinear_apply]
  cases j using Fin.cases <;> simp [slantedFace,height,sub_eq_add_neg]

theorem slantedFace_smooth (n : ℕ) : ContDiff ℝ ∞ (slantedFace n) := by
  rw [slantedFace_affine]
  exact contDiff_const.add (slantedLinear n).contDiff

theorem slantedFace_fderiv (n : ℕ) (y : Fin n → ℝ) :
    fderiv ℝ (slantedFace n) y=slantedLinear n := by
  rw [slantedFace_affine]
  exact ((slantedLinear n).hasFDerivAt.const_add (Pi.single 0 1)).fderiv

theorem slantedLinear_frame (n : ℕ) (j : Fin n) :
    slantedLinear n (Pi.single j 1)=frame n j.succ-frame n 0 := by
  rw [slantedLinear_apply]
  funext k
  cases k using Fin.cases <;> simp [frame,Pi.single_apply]

theorem slanted_cofactor (n : ℕ) (η : Form n) :
    η (fun j ↦ slantedLinear n (Pi.single j 1))=∑ i : Fin (n+1),faceCoefficient n i η := by
  simp_rw [slantedLinear_frame]
  exact AlternatingAffine.affine_cofactor η (frame n)

/-- The face opposite vertex zero is the slanted face; the other faces insert zero. -/
def face (n : ℕ) (j : Fin (n+2)) : (Fin n → ℝ) → (Fin (n+1) → ℝ) :=
  Fin.cases (slantedFace n) (fun i ↦ i.insertNth (α := fun _ ↦ ℝ) 0) j

theorem face_smooth (n : ℕ) (j : Fin (n+2)) : ContDiff ℝ ∞ (face n j) := by
  cases j using Fin.cases with
  | zero => exact slantedFace_smooth n
  | succ i => exact faceMap_smooth n i 0

theorem face_mem (n : ℕ) (j : Fin (n+2)) {y : Fin n → ℝ} (hy : y ∈ simplex n) :
    face n j y ∈ simplex (n+1) := by
  cases j using Fin.cases with
  | zero => exact slantedFace_mem n hy
  | succ i => exact lowerFace_mem n i hy

end ANNS.SimplexCurrents
