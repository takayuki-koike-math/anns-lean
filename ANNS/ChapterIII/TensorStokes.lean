module

public import ANNS.ChapterIII.TensorBidegree
public import ANNS.ChapterIII.TransposeDolbeault

/-! # ANNS III.2.100. Stokes separates into the two adjoint identities on arbitrary tests -/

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

def Stokes (T : Field (Test Ω) n →ₗ[ℂ] ℂ) : Prop :=
  ∀ η,T (onTests Ω .hol η + onTests Ω .anti η) = 0

def PartialStokes (T : Field (Test Ω) n →ₗ[ℂ] ℂ) : Prop :=
  ∀ s η,T (onTests Ω s η) = 0

theorem separate (ht : Bidimension p q T) (hs : Stokes T) : PartialStokes T := by
  have h (j k : ℕ) (θ : Field (Test Ω) n) (hθ : θ ∈ forms (Test Ω) n j k) :
      T (onTests Ω .hol θ) = 0 ∧ T (onTests Ω .anti θ) = 0 := by
    have he := hs θ
    rw [map_add] at he
    by_cases hh : (p,q) = (j+1,k)
    · have hn : (p,q) ≠ (j,k+1) := by rw [hh]; simp
      have hz := ht hn _ (anti_shift (partialOp (TestOp Ω) .anti) hθ)
      have hz' : T (onTests Ω .anti θ) = 0 := hz
      rw [hz',add_zero] at he
      exact ⟨he,hz'⟩
    have hz : T (onTests Ω .hol θ) = 0 := ht hh _ (hol_shift _ hθ)
    rw [hz,zero_add] at he
    exact ⟨hz,he⟩
  intro s η
  rw [← component_expansion η,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨j,k,A,B,rfl⟩ := exterior_decode i
  rw [← monomial_basis]
  cases s
  · exact (h j k _ (pure_mem _ _ _)).1
  · exact (h j k _ (pure_mem _ _ _)).2

theorem closed_reconstruct (h : IsCurrent T) (ht : Bidimension p q T)
    (hs : Stokes T) (s : Side) : onCurrents Ω s (reconstruct h) = 0 := by
  apply action_ext
  intro φ a
  rw [action_derivative s (reconstruct_type h ht),action_reconstruct,separate ht hs s,
    mul_zero,map_zero]
  rfl

end ANNS.ChapterIII.Bidegree.Frame
