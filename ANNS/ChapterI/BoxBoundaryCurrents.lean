module

public import ANNS.ChapterI.BoxFormStokes
public import ANNS.ChapterI.EuclideanCurrentDifferential
public import ANNS.ChapterI.ParametrizedFormCurrents

/-! # Oriented box faces as actual currents and higher-dimensional Stokes

Each boundary term is the existing integration current of an actual affine
face map. Their orientation signs are identified with the divergence formula.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory Topology TopologicalSpace
open scoped ContDiff

namespace ANNS.BoxFormStokes
open ExteriorDerivative

variable (n : ℕ)

def faceLinear (i : Fin (n+1)) : (Fin n → ℝ) →L[ℝ] Model n :=
  ContinuousLinearMap.pi (i.insertNth 0 (fun j ↦ ContinuousLinearMap.proj j))

theorem faceLinear_apply (i : Fin (n+1)) (x : Fin n → ℝ) : faceLinear n i x=i.insertNth 0 x := by
  funext j
  induction j using i.succAboveCases with
  | x => simp [faceLinear]
  | p j => simp [faceLinear]

theorem faceMap_eq (i : Fin (n+1)) (c : ℝ) :
    (fun x : Fin n → ℝ ↦ i.insertNth c x)=(fun x ↦ i.insertNth c 0+faceLinear n i x) := by
  funext x j
  rw [faceLinear_apply]
  induction j using i.succAboveCases with
  | x => simp
  | p j => simp

theorem faceMap_smooth (i : Fin (n+1)) (c : ℝ) : ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) c x) := by
  rw [faceMap_eq]
  exact contDiff_const.add (faceLinear n i).contDiff

theorem faceMap_fderiv (i : Fin (n+1)) (c : ℝ) (x : Fin n → ℝ) :
    fderiv ℝ (fun z : Fin n → ℝ ↦ i.insertNth c z) x=faceLinear n i := by
  rw [faceMap_eq]
  exact ((faceLinear n i).hasFDerivAt.const_add (i.insertNth c (0 : Fin n → ℝ))).fderiv

theorem faceLinear_frame (i : Fin (n+1)) (j : Fin n) :
    faceLinear n i (Pi.single j 1)=frame n (i.succAbove j) := by
  rw [faceLinear_apply]
  funext k
  induction k using i.succAboveCases with
  | x => simp [frame]
  | p k => simp [frame,Pi.single_apply,Fin.succAbove_right_injective.eq_iff]

def faceCurrent (a b : Model n) (i : Fin (n+1)) (c : ℝ) :
    StrongDual ℂ (Tests (Model n) ℂ n ⊤) :=
  ParametrizedForms.current (fun x : Fin n → ℝ ↦ i.insertNth c x) ((faceMap_smooth n i c).of_le (by simp))
    (fun j ↦ Pi.single j 1) volume ⟨Icc (a ∘ i.succAbove) (b ∘ i.succAbove),isCompact_Icc⟩

theorem faceCurrent_apply (a b : Model n) (i : Fin (n+1)) (c : ℝ)
    (η : Tests (Model n) ℂ n ⊤) :
    faceCurrent n a b i c η=∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      η (i.insertNth c x) (i.removeNth (frame n)) := by
  rw [faceCurrent,ParametrizedForms.current_apply]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  apply congrArg (η (i.insertNth c x))
  funext j
  change fderiv ℝ (i.insertNth c) x (Pi.single j 1)=frame n (i.succAbove j)
  rw [faceMap_fderiv,faceLinear_frame]

def boundaryCurrent (a b : Model n) : StrongDual ℂ (Tests (Model n) ℂ n ⊤) :=
  ∑ i : Fin (n+1),((-1 : ℤ)^i.val) • (faceCurrent n a b i (b i)-faceCurrent n a b i (a i))

theorem boundaryCurrent_apply (a b : Model n) (η : Tests (Model n) ℂ n ⊤) :
    boundaryCurrent n a b η=boundaryIntegral n η a b := by
  simp only [boundaryCurrent,sum_apply,smul_apply,sub_apply,faceCurrent_apply,boundaryIntegral,
    faceCoefficient,smul_sub]
  apply Finset.sum_congr rfl
  intro i _
  change ((-1 : ℤ)^i.val) •
    (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),η (i.insertNth (b i) x) (i.removeNth (frame n)))-
    ((-1 : ℤ)^i.val) •
    (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),η (i.insertNth (a i) x) (i.removeNth (frame n)))=
    (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),((-1 : ℤ)^i.val) • η (i.insertNth (b i) x) (i.removeNth (frame n)))-
    (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),((-1 : ℤ)^i.val) • η (i.insertNth (a i) x) (i.removeNth (frame n)))
  simp only [zsmul_eq_mul,integral_const_mul]

def boxCurrent (a b : Model n) : StrongDual ℂ (Tests (Model n) ℂ (n+1) ⊤) :=
  ParametrizedForms.current id contDiff_id (frame n) volume ⟨Icc a b,isCompact_Icc⟩

theorem boxCurrent_apply (a b : Model n) (η : Tests (Model n) ℂ (n+1) ⊤) :
    boxCurrent n a b η=∫ x in Icc a b,η x (frame n) := by
  rw [boxCurrent,ParametrizedForms.current_apply]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  change η x (fun i ↦ fderiv ℝ id x (frame n i))=η x (frame n)
  simp only [fderiv_id,ContinuousLinearMap.id_apply]

theorem current_stokes (a b : Model n) (hab : a ≤ b) :
    ExteriorDerivative.currentD (Model n) ℂ n 0 ⊤ (boxCurrent n a b)=-boundaryCurrent n a b := by
  apply ContinuousLinearMap.ext
  intro η
  rw [ExteriorDerivative.currentD_apply,boxCurrent_apply]
  simp only [testD_apply,Nat.zero_add,pow_one,neg_one_mul,neg_apply]
  rw [stokes_global n η η.contDiff a b hab,boundaryCurrent_apply]

end ANNS.BoxFormStokes
