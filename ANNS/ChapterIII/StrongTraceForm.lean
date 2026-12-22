module

public import ANNS.ChapterIII.GramUniformBound
public import ANNS.ChapterIII.TopInvariance

/-! # ANNS III.2.103. Strong positivity of the Gram trace and stability of the cone -/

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

theorem strong_zero (n p : ℕ) : StrongAt p (0 : Alg n) :=
  ⟨0,0,0,fun i ↦ Fin.elim0 i,by simp⟩

theorem strong_add {u v : Alg n} (hu : StrongAt p u) (hv : StrongAt p v) :
    StrongAt p (u+v) := by
  obtain ⟨k,c,f,hc,rfl⟩ := hu
  obtain ⟨l,d,g,hd,rfl⟩ := hv
  refine ⟨k+l,Fin.append c d,Fin.append f g,?_,?_⟩
  · exact Fin.addCases (fun i ↦ by simpa using hc i) (fun j ↦ by simpa using hd j)
  rw [Fin.sum_univ_add]
  simp

theorem strong_smul {u : Alg n} {z : ℂ} (hz : 0 ≤ z) (hu : StrongAt p u) :
    StrongAt p (z • u) := by
  obtain ⟨c,hc,rfl⟩ := (nonneg_iff_coeff z).mp hz
  obtain ⟨k,t,f,ht,rfl⟩ := hu
  exact ⟨k,fun i ↦ c*t i,f,fun i ↦ mul_nonneg hc (ht i),
    by simp only [Finset.smul_sum,smul_smul,ofReal_mul]⟩

theorem strong_sum {ι : Type} {v : ι → Alg n} (s : Finset ι)
    (h : ∀ i,StrongAt p (v i)) : StrongAt p (∑ i ∈ s,v i) := by
  induction s using Finset.induction_on with
  | empty => simpa using strong_zero n p
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact strong_add (h i) ih

theorem strong_trace (p n : ℕ) : StrongAt p (traceForm p n) := by
  apply strong_smul _ (strong_sum Finset.univ (fun i ↦ test_strong _))
  apply (nonneg_iff_coeff _).mpr
  exact ⟨((2:ℝ)^p)⁻¹,by positivity,by simp⟩

end ANNS.ChapterIII.Bidegree.Frame
