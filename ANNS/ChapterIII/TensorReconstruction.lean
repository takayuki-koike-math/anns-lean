module

public import ANNS.ChapterIII.CurrentAction
public import ANNS.ChapterIII.FrameWeight

/-! # ANNS III.2.100. Reconstruction of a coefficient current from a test functional continuous on each scalar component -/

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

open TopologicalSpace Filter Set
open scoped ContDiff Topology TensorProduct

variable {Ω : Opens (H n)}

open TensorProduct
variable {T : Field (Test Ω) n →ₗ[ℂ] ℂ}

def IsCurrent (T : Field (Test Ω) n →ₗ[ℂ] ℂ) : Prop :=
  ∀ w : Alg n,Continuous (fun φ : Test Ω ↦ T (φ ⊗ₜ[ℂ] w))

def entry (h : IsCurrent T) (i : Idx n) : Current Ω :=
  ⟨T.comp ((TensorProduct.mk ℂ (Test Ω) (Alg n)).flip (complementary i)),h _⟩

def reconstruct (h : IsCurrent T) : Field (Current Ω) n :=
  ∑ i : Idx n,entry h i ⊗ₜ[ℂ] exteriorBasis n i

theorem on_dual (h : IsCurrent T) (φ : Test Ω) (j : Idx n) :
    action Ω (reconstruct h) (φ ⊗ₜ[ℂ] complementary j) = T (φ ⊗ₜ[ℂ] complementary j) := by
  simp only [reconstruct,map_sum,LinearMap.sum_apply,action_basic,density_dual]
  simp [ite_mul]
  rfl

theorem tensor_dual_ext {R : Field (Test Ω) n →ₗ[ℂ] ℂ}
    (h : ∀ φ : Test Ω,∀ j : Idx n,T (φ ⊗ₜ[ℂ] complementary j) =
      R (φ ⊗ₜ[ℂ] complementary j)) : T = R := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro φ
  apply (exteriorBasis n).ext
  intro i
  have he := h φ iᶜ
  rw [complementary,compl_compl,tmul_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  have hn := density_complement_ne (n := n) (iᶜ)
  rw [compl_compl] at hn
  exact mul_left_cancel₀ (inv_ne_zero hn) he

theorem action_reconstruct (h : IsCurrent T) : action Ω (reconstruct h) = T :=
  tensor_dual_ext (on_dual h)

end ANNS.ChapterIII.Bidegree.Frame
