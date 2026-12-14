module

public import ANNS.ChapterI.CompactCylinderDualHomotopy
public import ANNS.ChapterI.CompactCubeGenerator
public import ANNS.ChapterI.EuclideanCurrentDifferential

/-! # I.8.52: arbitrary-current primitives on the actual open cube

Currents are the strong duals of mathlib LF test-form spaces. Iterating the
proved continuous cylinder homotopy constructs primitives off the top test
degree. The index is the test-form degree, not the geometric current degree.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactCube
open CompactCylinder ExteriorDerivative

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]

abbrev Current (n p : ℕ) := StrongDual ℂ (Tests (Model n) F p (domain n))

def currentBoundary (n p : ℕ) : Current F n (p+1) →L[ℂ] Current F n p :=
  Distribution.extend (testD (Model n) F p (domain n))

def CurrentClosed (n : ℕ) : (p : ℕ) → Current F n p → Prop
  | 0,_ => True
  | p+1,T => currentBoundary F n p T=0

theorem current_primitive_off_top : ∀ (n p : ℕ) (T : Current F n p),
    p ≠ n → CurrentClosed F n p T →
      ∃ S : Current F n (p+1),currentBoundary F n p S=T
  | 0,0,_,h,_ => False.elim (h rfl)
  | 0,p+1,T,_,_ => by
    refine ⟨0,?_⟩
    rw [map_zero]
    apply ContinuousLinearMap.ext
    intro η
    change (0 : ℂ)=T η
    rw [ZeroDimensionalForms.positive_test_zero (domain 0) η,map_zero]
  | n+1,0,T,_,_ =>
    ⟨dualHomotopy (domain n) unitKernel unitKernel_mass T,
      dual_homotopy_zero (domain n) unitKernel unitKernel_mass T⟩
  | n+1,p+1,T,h,hT => by
    have hS : CurrentClosed F n p (dualThom (domain n) unitKernel T) := by
      cases p with
      | zero => trivial
      | succ p => exact dualThom_closed (domain n) unitKernel T hT
    obtain ⟨S,hS⟩ := current_primitive_off_top n p (dualThom (domain n) unitKernel T)
      (fun he ↦ h (congrArg Nat.succ he)) hS
    refine ⟨dualHomotopy (domain n) unitKernel unitKernel_mass T-dualIntegrate (domain n) S,?_⟩
    have hH := dual_homotopy_formula (domain n) unitKernel unitKernel_mass T
    change Distribution.extend (testD (ℝ × Model n) F p (cylinder (domain n))) T=0 at hT
    rw [hT,map_zero,add_zero] at hH
    rw [map_sub]
    change Distribution.extend (testD (ℝ × Model n) F (p+1) (cylinder (domain n)))
        (dualHomotopy (domain n) unitKernel unitKernel_mass T)-
      Distribution.extend (testD (ℝ × Model n) F (p+1) (cylinder (domain n)))
        (dualIntegrate (domain n) S)=T
    rw [hH,dualIntegrate_d]
    change Distribution.extend (testD (Model n) F p (domain n)) S=
      dualThom (domain n) unitKernel T at hS
    rw [hS]
    simp only [sub_neg_eq_add,sub_add_cancel]

theorem signed_current_primitive_off_top (n p q : ℕ) (T : Current F n p)
    (hp : p ≠ n) (hT : CurrentClosed F n p T) :
    ∃ S : Current F n (p+1),currentD (Model n) F p q (domain n) S=T := by
  obtain ⟨S,hS⟩ := current_primitive_off_top F n p T hp hT
  refine ⟨(((-1 : ℂ)^(q+1))⁻¹) • S,?_⟩
  change ((-1 : ℂ)^(q+1)) • currentBoundary F n p (((-1 : ℂ)^(q+1))⁻¹ • S)=T
  rw [map_smul,hS,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),one_smul]

end ANNS.CompactCube

