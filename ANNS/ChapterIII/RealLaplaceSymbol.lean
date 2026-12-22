module

public import ANNS.ChapterI.EllipticDistributionRegularity
public import ANNS.ChapterIII.PairedLebesgue
public import ANNS.ChapterIII.DolbeaultGrothendieckCharts

/-! # ANNS III.2.114. The real scalar Laplacian as an elliptic system in the notation of I.8.40 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open ANNS.EllipticLocal ANNS.CoordinatePDE ANNS.SmoothPartials ANNS.SmoothFields
open ComplexGeometry.Atlas.Paired
open scoped ComplexOrder
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

def twice (i : Fin n) : MultiIndex n 2 := wordIndex (fun _ ↦ i)

theorem twice_word (i : Fin n) : canonicalWord (twice i) = [i,i] := by
  have h := canonicalWord_perm (fun _ : Fin 2 ↦ i)
  rw [List.ofFn_const,List.perm_replicate] at h
  exact h

theorem twice_injective : Injective (twice (n := n)) := by
  intro i j h
  have ht := congrArg canonicalWord h
  simpa only [twice_word,List.cons.injEq,and_true,and_self] using ht

def twiceJet (i : Fin n) : JetIndex n 2 := ⟨Fin.last 2,twice i⟩

theorem twiceJet_injective : Injective (twiceJet (n := n)) := by
  intro i j h
  unfold twiceJet at h
  have he := sigma_mk_injective h
  exact twice_injective he

def lap (n : ℕ) : Coefficients n 1 2 := fun z _ _ _ ↦
  if z ∈ range twiceJet then 1 else 0

theorem lap_smooth (U : Set (Chart n)) : SmoothCoefficients U (lap n) :=
  fun _ _ _ ↦ contDiffOn_const

theorem lap_value (x : Chart n) (a b : Fin 1) (i : Fin n) : lap n (twiceJet i) x a b = 1 :=
  ite_eq_left ⟨i,rfl⟩

theorem twice_monomial (i : Fin n) (ξ : Fin n → ℂ) : ANNS.CoordinatePDE.monomial (twice i) ξ = (ξ i)^2 := by
  rw [ANNS.CoordinatePDE.monomial,Finset.prod_eq_single i]
  · rw [twice,wordIndex_apply,List.ofFn_const,List.count_replicate_self]
  · intro j _ hj
    rw [twice,wordIndex_apply,List.ofFn_const,List.count_eq_zero_of_not_mem
      (by simp [hj]),pow_zero]
  simp

theorem lap_symbol (x : Chart n) (ξ : Chart n) (v : Fin 1 → ℂ) (a : Fin 1) :
    symbol (lap n) x (realCovector ξ) v a = ((∑ i,ξ i ^ 2 : ℝ) : ℂ) * v a := by
  rw [symbol_apply,Complex.ofReal_sum,Finset.sum_mul]
  symm
  apply Fintype.sum_of_injective twice twice_injective
  · intro α hα
    have hn : (⟨Fin.last 2,α⟩ : JetIndex n 2) ∉ range twiceJet := by
      rintro ⟨i,hi⟩
      unfold twiceJet at hi
      have he := sigma_mk_injective hi
      exact hα ⟨i,he⟩
    simp only [lap,ite_eq_right hn,mul_zero,zero_mul,Finset.sum_const_zero]
  · intro i
    rw [twice_monomial,Finset.sum_eq_single a]
    · rw [show lap n ⟨Fin.last 2,twice i⟩ x a a = 1 from lap_value x _ _ i,mul_one,
        Complex.ofReal_pow]
      rfl
    · intro b _ hb
      exact (hb (Subsingleton.elim _ _)).elim
    exact fun ha ↦ (ha (Finset.mem_univ _)).elim

theorem lap_elliptic (x : Chart n) : EllipticAt (lap n) x := by
  intro ξ hξ u v huv
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hξ
  have hp : 0 < ∑ j,ξ j ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  funext a
  have he := congrFun huv a
  rw [lap_symbol,lap_symbol] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne') he

end ANNS.ChapterIII.LocalDolbeault
