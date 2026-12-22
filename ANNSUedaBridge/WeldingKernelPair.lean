module

public import ANNSUedaBridge.WeldingFlatReduction
public import ANNS.ChapterII.CauchyOperator
public import ANNS.ChapterIII.DirichletWeyl

/-! # ANNS III.3.11. Absolute integrability for transposition of the plane Cauchy transform. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

open MeasureTheory
open ANNS.ChapterII.CauchyOperator
open ANNS.ChapterIII.Uniformization.Planar
open scoped ENNReal
variable {D : Set ℂ} {u : ℂ → ℝ}

theorem kernel_norm : LocallyIntegrable (fun z : ℂ => ‖z⁻¹‖) := by
  intro z
  obtain ⟨V,v,i⟩ := kernel_L1 z
  exact ⟨V,v,i.norm⟩

theorem kernel_pair (a : Continuous F) (b : HasCompactSupport F)
    (i : Continuous G) (j : HasCompactSupport G) :
    Integrable (uncurry fun x y : ℂ => (y-x)⁻¹ * G y * F x) (volume.prod volume) := by
  have j' : HasCompactSupport (fun z => ‖G z‖) :=
    j.mono fun z hz e => hz (by simp [e])
  have b' : HasCompactSupport (fun z => ‖F z‖) :=
    b.mono fun z hz e => hz (by simp [e])
  have c : Continuous (fun x : ℂ => ∫ y : ℂ, ‖G y‖ * ‖(x-y)⁻¹‖) :=
    j'.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ) i.norm kernel_norm
  have e : Measurable (uncurry fun x y : ℂ => (y-x)⁻¹ * G y * F x) :=
    (((measurable_snd.sub measurable_fst).inv).mul
      (i.measurable.comp measurable_snd)).mul (a.measurable.comp measurable_fst)
  apply (integrable_prod_iff e.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun x => (kernel_test x i j).mul_const (F x),?_⟩
  have h := (c.locallyIntegrable (μ:=volume)).integrable_smul_right_of_hasCompactSupport a.norm b'
  convert h using 1
  ext1 x
  simp only [Function.uncurry,norm_mul,integral_mul_const,smul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [← neg_sub x y,inv_neg,norm_neg,mul_comm]

end Welding
end
end ANNS.ChapterIII.Dynamics
