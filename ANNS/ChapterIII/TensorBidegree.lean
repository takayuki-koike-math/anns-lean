module

public import ANNS.ChapterIII.TensorReconstruction

/-! # ANNS III.2.100. Bidegree from vanishing against tests of all other types -/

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

variable {s t : ℕ}

theorem monomial_mul (A : Index p n) (B : Index q n) (C : Index s n) (D : Index t n) :
    ofType (p+s) (q+t) (monomial A B * monomial C D) := by
  rw [ofType,monomial,monomial,mul_assoc,← mul_assoc (word .anti _),word_comm .anti .hol,
    smul_mul_assoc,mul_smul_comm,mul_assoc (word .hol (selector C).row),← mul_assoc,
    ← word_append,← word_append,tmul_smul]
  exact Submodule.smul_mem _ _ (pure_mem _ _ _)

theorem dual_indices (A : Index p n) (B : Index q n)
    {C : Index s n} {D : Index t n} (h : (code A B)ᶜ = code C D) :
    (n,n) = (p+s,q+t) := by
  by_contra he
  apply density_complement_ne (code A B)
  rw [h,← monomial_basis,← monomial_basis]
  exact density_zero (monomial_mul A B C D) he

def Bidimension (p q : ℕ) (T : Field (Test Ω) n →ₗ[ℂ] ℂ) : Prop :=
  ∀ {j k : ℕ},(p,q) ≠ (j,k) → ∀ η ∈ forms (Test Ω) n j k,T η = 0

theorem reconstruct_type (h : IsCurrent T) (ht : Bidimension p q T) :
    reconstruct h ∈ forms (Current Ω) n (n-p) (n-q) := by
  apply Submodule.sum_mem
  intro i _
  obtain ⟨j,k,A,B,rfl⟩ := exterior_decode i
  by_cases he : (j,k) = (n-p,n-q)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [← monomial_basis]
    exact pure_mem _ _ _
  obtain ⟨r,s,C,D,hd⟩ := exterior_decode (code A B)ᶜ
  have hn : (p,q) ≠ (r,s) := by
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (dual_indices A B hd.symm)
    intro e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact he (Prod.ext (by dsimp; omega) (by dsimp; omega))
  have hz : entry h (code A B) = 0 := by
    apply ContinuousLinearMap.ext
    intro φ
    change T (φ ⊗ₜ[ℂ] complementary (code A B)) = 0
    apply ht hn
    rw [complementary,← hd,← monomial_basis C D,tmul_smul]
    exact Submodule.smul_mem _ _ (pure_mem _ _ _)
  rw [hz,zero_tmul]
  exact Submodule.zero_mem _

end ANNS.ChapterIII.Bidegree.Frame
