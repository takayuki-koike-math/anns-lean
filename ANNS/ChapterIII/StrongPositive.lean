module

public import ANNS.ChapterIII.WeakPositive
public import ANNS.ChapterIII.OmegaPower

/-! # ANNS III.1.6. Strong and weak positivity in degrees 1 and n -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ExteriorAlgebra ComplexTangent Matrix Positivity
open scoped Matrix ComplexOrder
open scoped TensorProduct

variable {n p q : ℕ}

open OneOne

def StrongAt (p : ℕ) (v : Alg n) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℝ) (f : Fin k → Fin p → H n),
    (∀ i, 0 ≤ c i) ∧ v = ∑ i, (c i : ℂ) • pair (f i) (f i)

theorem StrongAt.weak {v : Alg n} (h : StrongAt p v) (hd : p+q = n) :
    SemipositiveAt q v := by
  subst n
  obtain ⟨k,c,f,hc,rfl⟩ := h
  intro A
  let M (i : Fin k) : Mat (p+q) := Matrix.of (Fin.append (f i) A.row)
  have ht (i : Fin k) : pair (f i) (f i) * test A =
      ((normSq (M i).det : ℝ) : ℂ) • volume (p+q) := by
    rw [test,pair_append]
    exact (pair_det (M i) (M i)).trans (by rw [Complex.mul_conj])
  refine ⟨∑ i, c i * normSq (M i).det,Finset.sum_nonneg
    (fun i _ ↦ mul_nonneg (hc i) (normSq_nonneg _)),?_⟩
  simp only [Finset.sum_mul,smul_mul_assoc,ht,smul_smul,ofReal_sum,ofReal_mul,Finset.sum_smul]

theorem remark_1_6_top (z : ℂ) :
    StrongAt n (z • volume n) ↔ SemipositiveAt 0 (z • volume n) := by
  refine ⟨fun h ↦ h.weak rfl, fun h ↦ ?_⟩
  obtain ⟨c,hc,rfl⟩ := (nonneg_iff_coeff _).mp ((top_semipositive z).mp h)
  exact ⟨1,fun _ ↦ c,fun _ ↦ Pi.basisFun ℂ (Fin n),fun _ ↦ hc,by simp [volume]⟩

theorem expand_rank_one (v : H n) :
    pair ![v] ![v] = ∑ i, ∑ j, (v i * conj (v j)) • pair (singleRow i).row (singleRow j).row := by
  rw [pair_single]
  conv_lhs => rw [← NormalCoordinates.coordinates_sum v]
  have hconj (i : Fin n) : conj (v i • e i) = conj (v i) • conj (e i) := by
    funext j
    exact map_mul (starRingEnd ℂ) (v i) (e i j)
  simp only [singleRow_words,pair_single,map_sum,hconj,gen,Finset.sum_mul,
    Finset.mul_sum,Finset.smul_sum,map_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ring

theorem strong_of_psd {A : Mat n} (hA : A.PosSemidef) : StrongAt 1 (ppForm singleRow A) := by
  let h := hA.isHermitian
  let U : Mat n := h.eigenvectorUnitary
  refine ⟨n,h.eigenvalues,fun i ↦ ![U.col i],h.posSemidef_iff_eigenvalues_nonneg.mp hA,?_⟩
  have he (j k : Fin n) : A j k =
      ∑ i, (h.eigenvalues i : ℂ) * (U j i * conj (U k i)) := by
    conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
    change (U * Matrix.diagonal (fun i ↦ (h.eigenvalues i : ℂ)) * Uᴴ) j k = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_diagonal,conjTranspose_apply,star_def]
    ring
  simp only [ppForm,he,Finset.sum_smul,expand_rank_one,Finset.smul_sum,smul_smul,Matrix.col,Matrix.transpose_apply]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

theorem remark_1_6_one (hn : 1 ≤ n) {A : Mat n} (hA : A.IsHermitian) :
    StrongAt 1 (ppForm singleRow A) ↔ SemipositiveAt (n-1) (ppForm singleRow A) :=
  ⟨fun h ↦ h.weak (Nat.add_sub_of_le hn),
    fun h ↦ strong_of_psd ((lemma_1_7_iii hn hA).mp h)⟩

end ANNS.ChapterIII.Bidegree
