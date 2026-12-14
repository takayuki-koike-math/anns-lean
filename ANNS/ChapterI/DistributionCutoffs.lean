module

public import ANNS.ChapterI.WirtingerSobolev
public import ANNS.ChapterI.WirtingerL2Energy

/-! # Cutoffs and the actual weak d-bar operator

Multiplication by a Schwartz coefficient obeys the distributional product
rule. This supplies the cutoff step before local Sobolev regularity. No
separate real weak derivatives of the original L2 function are assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open TemperedDistribution LineDeriv MeasureTheory
open scoped SchwartzMap

namespace ANNS.DistributionCutoffs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem schwartz_product_derivative (a φ : 𝓢(E,ℂ)) (v : E) :
    lineDerivOp v (SchwartzMap.smulLeftCLM ℂ a φ)=
      SchwartzMap.smulLeftCLM ℂ (lineDerivOp v a) φ+
        SchwartzMap.smulLeftCLM ℂ a (lineDerivOp v φ) := by
  ext x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv,add_apply,
    SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (lineDerivOp v a).hasTemperateGrowth]
  rw [SchwartzMap.smulLeftCLM_apply a.hasTemperateGrowth]
  change fderiv ℝ ((a : E → ℂ)*(φ : E → ℂ)) x v=
    fderiv ℝ a x v*φ x+a x*fderiv ℝ φ x v
  rw [fderiv_mul a.differentiableAt φ.differentiableAt]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem distribution_product_derivative (a : 𝓢(E,ℂ)) (u : 𝓢'(E,F)) (v : E) :
    lineDerivOp v (smulLeftCLM F a u)=
      smulLeftCLM F (lineDerivOp v a) u+smulLeftCLM F a (lineDerivOp v u) := by
  ext φ
  simp only [lineDerivOp_apply_apply,smulLeftCLM_apply_apply,add_apply,
    schwartz_product_derivative,map_neg,map_add]
  abel

theorem coefficient_smul (c : ℂ) (a : 𝓢(E,ℂ)) :
    smulLeftCLM F (c • a)=c • smulLeftCLM F a :=
  smulLeftCLM_smul a.hasTemperateGrowth c

theorem coefficient_add (a b : 𝓢(E,ℂ)) :
    smulLeftCLM F (a+b)=smulLeftCLM F a+smulLeftCLM F b :=
  smulLeftCLM_add a.hasTemperateGrowth b.hasTemperateGrowth

theorem dbar_product {n : ℕ} (a : 𝓢(WeakWirtinger.Space n,ℂ))
    (u : 𝓢'(WeakWirtinger.Space n,F)) (j : Fin n) :
    WirtingerSobolev.dbar j (smulLeftCLM F a u)=
      smulLeftCLM F (WirtingerEnergy.dbar j a) u+
        smulLeftCLM F a (WirtingerSobolev.dbar j u) := by
  simp only [WirtingerSobolev.dbar,WirtingerEnergy.dbar,distribution_product_derivative,
    coefficient_smul,coefficient_add,add_apply,smul_apply,map_smul,map_add]
  module

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [CompleteSpace F] (μ : Measure E) [μ.IsAddHaarMeasure]

def lp (a : 𝓢(E,ℂ)) (u : Lp F 2 μ) : Lp F 2 μ := a.toLp ⊤ μ • u

theorem lp_distribution (a : 𝓢(E,ℂ)) (u : Lp F 2 μ) :
    Lp.toTemperedDistributionCLM F μ 2 (lp μ a u)=
      smulLeftCLM F a (Lp.toTemperedDistributionCLM F μ 2 u) :=
  Lp.toTemperedDistribution_smul_eq a.hasTemperateGrowth (a.memLp_top μ) u

omit [CompleteSpace F] in
theorem lp_coe (a : 𝓢(E,ℂ)) (u : Lp F 2 μ) :
    (lp μ a u : E → F)=ᵐ[μ] (fun x ↦ a x • u x) := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (a.toLp ⊤ μ) u,
    (a.memLp_top μ).coeFn_toLp] with x hx ha
  change (lp μ a u) x=(a.toLp ⊤ μ) x • u x at hx
  change (a.toLp ⊤ μ) x=a x at ha
  rw [ha] at hx
  exact hx

omit [CompleteSpace F] in
theorem lp_agrees_on (a : 𝓢(E,ℂ)) (u : Lp F 2 μ) {U : Set E}
    (hU : MeasurableSet U) (ha : ∀ x ∈ U,a x=1) :
    (lp μ a u : E → F)=ᵐ[μ.restrict U] (u : E → F) := by
  filter_upwards [ae_restrict_of_ae (lp_coe μ a u),ae_restrict_mem hU] with x hx hxU
  rw [hx,ha x hxU,one_smul]

end ANNS.DistributionCutoffs
