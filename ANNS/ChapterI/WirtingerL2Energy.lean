module

public import ANNS.ChapterI.WirtingerSobolev
public import ANNS.ChapterI.SchwartzL2Energy
public import ANNS.ChapterI.DistributionRealizations

/-! # I.8.38(iii): the actual multidimensional d-bar energy identity

Schwartz functions with Hilbert-space fibers satisfy the classical identity
for ANNS's negative Laplacian. Compact smooth cutoff functions are included.
All inner products are the actual Haar L2 inner products; the real coordinate
basis and the factor four are calculated, not postulated.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory LineDeriv
open scoped SchwartzMap Laplacian

namespace ANNS.WirtingerEnergy
open WeakWirtinger

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def dbar {n : ℕ} (j : Fin n) (f : 𝓢(Space n,F)) : 𝓢(Space n,F) :=
  (1/2 : ℂ) • (lineDerivOp (realDirection j) f+Complex.I • lineDerivOp (imagDirection j) f)

def del {n : ℕ} (j : Fin n) (f : 𝓢(Space n,F)) : 𝓢(Space n,F) :=
  (1/2 : ℂ) • (lineDerivOp (realDirection j) f-Complex.I • lineDerivOp (imagDirection j) f)

theorem lineDeriv_comm {n : ℕ} (v w : Space n) (f : 𝓢(Space n,F)) :
    lineDerivOp v (lineDerivOp w f)=lineDerivOp w (lineDerivOp v f) := by
  apply SchwartzMap.injective_toLp 2 (volume : Measure (Space n))
  apply DistributionRealization.embedding_injective volume
  simp only [Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistribution_toLp_eq,
    ← TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]
  exact WirtingerSobolev.lineDeriv_comm v w _

theorem del_dbar {n : ℕ} (j : Fin n) (f : 𝓢(Space n,F)) :
    (4 : ℂ) • del j (dbar j f)=
      lineDerivOp (realDirection j) (lineDerivOp (realDirection j) f)+
      lineDerivOp (imagDirection j) (lineDerivOp (imagDirection j) f) := by
  simp only [del,dbar,lineDerivOp_smul,lineDerivOp_add,smul_add,smul_sub,smul_smul]
  rw [lineDeriv_comm (imagDirection j) (realDirection j)]
  module_nf
  simp [Complex.I_sq]

theorem laplacian_dbar {n : ℕ} (f : 𝓢(Space n,F)) :
    Δ f=∑ j : Fin n,(4 : ℂ) • del j (dbar j f) := by
  rw [SchwartzMap.laplacian_eq_sum (WirtingerSobolev.realBasis n),Fintype.sum_sigma]
  simp only [Fin.sum_univ_two,WirtingerSobolev.realBasis_zero,WirtingerSobolev.realBasis_one,del_dbar]

omit [CompleteSpace F] in
theorem del_adjoint {n : ℕ} (j : Fin n) (f g : 𝓢(Space n,F)) :
    inner ℂ ((del j f).toLp 2 volume) (g.toLp 2 volume)=
      -inner ℂ (f.toLp 2 volume) ((dbar j g).toLp 2 volume) := by
  simp only [del,dbar,← SchwartzMap.toLpCLM_apply (𝕜 := ℂ),map_smul,map_add,map_sub,
    inner_smul_left,inner_sub_left,inner_smul_right,inner_add_right]
  simp only [SchwartzMap.toLpCLM_apply,SchwartzEnergy.derivative_skew_left]
  simp only [starRingEnd_apply,star_div₀,star_one,star_ofNat,
    show star (Complex.I : ℂ) = -Complex.I from Complex.conj_I]
  ring

theorem energy_inner {n : ℕ} (f : 𝓢(Space n,F)) :
    inner ℂ ((-Δ f).toLp 2 volume) (f.toLp 2 volume)=
      (4 : ℂ)*∑ j : Fin n,inner ℂ ((dbar j f).toLp 2 volume) ((dbar j f).toLp 2 volume) := by
  rw [laplacian_dbar]
  simp only [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ),map_neg,map_sum,map_smul,
    inner_neg_left,sum_inner,inner_smul_left,map_ofNat]
  simp only [SchwartzMap.toLpCLM_apply,del_adjoint]
  simp only [mul_neg,Finset.sum_neg_distrib,neg_neg,Finset.mul_sum]

theorem energy_norm {n : ℕ} (f : 𝓢(Space n,F)) :
    inner ℂ ((-Δ f).toLp 2 volume) (f.toLp 2 volume)=
      (4 : ℂ)*∑ j : Fin n,((‖(dbar j f).toLp 2 volume‖^2 : ℝ) : ℂ) := by
  rw [energy_inner]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

end ANNS.WirtingerEnergy
