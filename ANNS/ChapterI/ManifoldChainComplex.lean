/-
The signed double-sum cancellation below adapts mathlib's
AlgebraicTopology.AlternatingFaceMapComplex.d_squared.
Copyright (c) 2021 Joël Riou. All rights reserved.
Authors of the upstream proof: Joël Riou, Adam Topaz, Johan Commelin.
That adapted portion is released under Apache 2.0; see
ThirdPartyLicenses/mathlib-Apache-2.0.txt and docs/THIRD_PARTY_NOTICES.md.
-/
module

public import ANNS.ChapterI.ManifoldChainStokes
public import ANNS.ChapterI.SimplexFaceIdentities

/-! # I.8.41: the actual smooth face-chain boundary squares to zero

This is a combinatorial equality of finite chains, not merely an equality
of their integration currents. Neighborhood data in smooth simplices are
also preserved by the face identities.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function
open scoped ContDiff Manifold

namespace ANNS.SimplexCurrents

/-- Pair the two orders of deleting vertices, with their opposite signs. -/
theorem alternating_double_sum_zero {V : Type*} [AddCommGroup V] (n : ℕ)
    (f : Fin (n+2) → Fin (n+3) → V)
    (hf : ∀ i j (h : j.val ≤ i.val),f i j=f (j.castLT (lt_of_le_of_lt h i.isLt)) i.succ) :
    (∑ i : Fin (n+2),∑ j : Fin (n+3),((-1 : ℤ)^j.val*(-1)^i.val) • f i j)=0 := by
  classical
  rw [← Finset.sum_product',Finset.univ_product_univ]
  let P := Fin (n+2) × Fin (n+3)
  let S : Finset P := {ij | ij.2.val ≤ ij.1.val}
  rw [← Finset.sum_add_sum_compl S,← eq_neg_iff_add_eq_zero,← Finset.sum_neg_distrib]
  let φ : ∀ ij : P,ij ∈ S → P := fun ij hij ↦
    (ij.2.castLT (lt_of_le_of_lt (Finset.mem_filter.mp hij).2 ij.1.isLt),ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp only [S,φ,Finset.compl_filter,Finset.mem_filter_univ,Fin.val_succ,Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' h
    apply Prod.ext
    · exact Fin.succ_inj.mp (congrArg Prod.snd h)
    · apply Fin.ext
      exact congrArg (fun p : P ↦ p.1.val) h
  · rintro ⟨i',j'⟩ hij'
    simp only [S,Finset.compl_filter,Finset.mem_filter_univ,not_le] at hij'
    have hne : j' ≠ 0 := by intro h; subst j'; simp at hij'
    refine ⟨(j'.pred hne,i'.castSucc),?_,?_⟩
    · simp only [S,Finset.mem_filter_univ,Fin.val_castSucc,Fin.val_pred]
      omega
    · simp only [φ,Fin.castLT_castSucc,Fin.succ_pred]
  · rintro ⟨i,j⟩ hij
    dsimp only [φ]
    rw [← neg_smul]
    have hle : j.val ≤ i.val := (Finset.mem_filter.mp hij).2
    rw [hf i j hle]
    congr 1
    simp only [Fin.val_castLT,Fin.val_succ,pow_succ]
    ring

end ANNS.SimplexCurrents

namespace ANNS.ManifoldSimplexCurrents

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}

@[ext] theorem NearSimplex.ext {σ τ : NearSimplex E M n}
    (hm : σ.map=τ.map) (hU : σ.neighborhood=τ.neighborhood) : σ=τ := by
  cases σ
  cases τ
  cases hm
  cases hU
  rfl

theorem faceSimplex_comp_ordered (σ : NearSimplex E M (n+2))
    (i : Fin (n+2)) (j : Fin (n+3)) (h : j.val ≤ i.val) :
    faceSimplex (faceSimplex σ j) i=
      faceSimplex (faceSimplex σ i.succ) (j.castLT (lt_of_le_of_lt h i.isLt)) := by
  apply NearSimplex.ext
  · exact congrArg (fun f ↦ σ.map ∘ f) (SimplexCurrents.face_comp_ordered n i j h)
  · exact congrArg (fun f ↦ f ⁻¹' σ.neighborhood) (SimplexCurrents.face_comp_ordered n i j h)

theorem chainBoundary_simplexBoundary (σ : NearSimplex E M (n+2)) :
    chainBoundary (simplexBoundary σ)=0 := by
  classical
  have he : chainBoundary (simplexBoundary σ)=
      ∑ j : Fin (n+3),((-1 : ℤ)^j.val) • simplexBoundary (faceSimplex σ j) := by
    rw [simplexBoundary,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_zsmul,chainBoundary_single,one_smul]
  rw [he]
  simp only [simplexBoundary,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply SimplexCurrents.alternating_double_sum_zero n
  intro i j h
  rw [faceSimplex_comp_ordered σ i j h]

theorem chainBoundary_square (s : NearSimplex E M (n+2) →₀ ℂ) :
    chainBoundary (chainBoundary s)=0 := by
  classical
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add,hs,ht,add_zero]
  | single σ z =>
    rw [chainBoundary_single,map_smul,chainBoundary_simplexBoundary,smul_zero]

theorem chainBoundary_comp (n : ℕ) :
    (chainBoundary (E := E) (M := M) (n := n)).comp (chainBoundary (n := n+1))=0 := by
  apply LinearMap.ext
  exact chainBoundary_square

end ANNS.ManifoldSimplexCurrents
