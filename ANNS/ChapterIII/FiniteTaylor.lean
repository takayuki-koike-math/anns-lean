module

public import ANNS.ChapterIII.SubspaceMap
public import ANNS.ChapterI.CommutativeAlgebra
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # ANNS III.2.34. Appendix p.900. Polynomials of total degree < n give the entire quotient modulo mⁿ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace FiniteTaylor

open MvPolynomial

variable {B D : Type} [CommRing B] [CommRing D] {σ : Type} [Fintype σ]
    {I : Ideal B} {c : ℂ →+* B} {z : σ → B}

structure Parameters (I : Ideal B) (c : ℂ →+* B) (z : σ → B) : Prop where
  spans : I = Ideal.span (Set.range z)
  residue : ∀ f : B, ∃ b : ℂ, f - c b ∈ I

omit [Fintype σ] in
theorem Parameters.mem (h : Parameters I c z) (i : σ) : z i ∈ I := by
  rw [h.spans]
  exact Ideal.subset_span ⟨i,rfl⟩

theorem Parameters.decompose (h : Parameters I c z) (f : B) :
    ∃ (b : ℂ) (g : σ → B), f - c b = ∑ i, g i * z i := by
  obtain ⟨b,hb⟩ := h.residue f
  rw [h.spans] at hb
  obtain ⟨g,hg⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hb
  exact ⟨b,g,hg.symm⟩

theorem Parameters.approx (h : Parameters I c z) (n : ℕ) (f : B) :
    ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ n ∧ f - eval₂Hom c z P ∈ I ^ (n+1) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨b,hb⟩ := h.residue f
    exact ⟨C b,(totalDegree_C b).le,by rw [eval₂Hom_C,pow_one]; exact hb⟩
  | succ n ih =>
    obtain ⟨b,g,hg⟩ := h.decompose f
    choose P hP he using fun i ↦ ih (g i)
    refine ⟨C b + ∑ i, P i * MvPolynomial.X i,?_,?_⟩
    · apply (totalDegree_add _ _).trans
      apply max_le
      · rw [totalDegree_C]; exact Nat.zero_le _
      apply totalDegree_finsetSum_le
      intro i _
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (hP i) (totalDegree_X i).le)
    rw [map_add,eval₂Hom_C,map_sum,← sub_sub,hg,← Finset.sum_sub_distrib,pow_succ I (n+1)]
    apply Ideal.sum_mem
    intro i _
    rw [map_mul,eval₂Hom_X',← sub_mul]
    exact Ideal.mul_mem_mul (he i) (h.mem i)

end FiniteTaylor

end ANNS.ChapterIII.ComplexGeometry
