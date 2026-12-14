module

public import ANNS.ChapterI.UnboundedAdjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # I.8.62: boundary terms obstruct adjointness on an incomplete interval

The functions x and 1 are actual vectors in L2((0,1),C). Their inner products
give 1/2 and -1/2. Any operator domains containing x with the prescribed
derivative actions therefore fail the formal-adjoint identity on those domains.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace ContDiff

namespace ANNS.IntervalAdjoint

abbrev μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
abbrev H := Lp ℂ 2 μ

theorem coordinate_smooth : ContDiff ℝ ∞ (fun x : ℝ ↦ (x : ℂ)) :=
  Complex.ofRealCLM.contDiff

theorem coordinate_deriv (x : ℝ) : deriv (fun t : ℝ ↦ (t : ℂ)) x=1 := by
  convert! (Complex.ofRealCLM.hasDerivAt (x := x)).deriv using 1

theorem coordinate_memLp : MemLp (fun x : ℝ ↦ (x : ℂ)) 2 μ := by
  have htop : MemLp (fun x : ℝ ↦ (x : ℂ)) ⊤ μ := by
    apply memLp_top_of_bound Complex.continuous_ofReal.aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1] using hx.2.le
  exact htop.mono_exponent (by simp)

def coordinate : H := coordinate_memLp.toLp (fun x : ℝ ↦ (x : ℂ))
def unit : H := (memLp_const (1 : ℂ)).toLp (fun _ : ℝ ↦ (1 : ℂ))

theorem coordinate_ae : coordinate =ᵐ[μ] (fun x : ℝ ↦ (x : ℂ)) := MemLp.coeFn_toLp _
theorem unit_ae : unit =ᵐ[μ] (fun _ : ℝ ↦ (1 : ℂ)) := MemLp.coeFn_toLp _

theorem coordinate_derivative_memLp : MemLp (fun x : ℝ ↦ deriv (fun t : ℝ ↦ (t : ℂ)) x) 2 μ := by
  simpa only [coordinate_deriv] using (memLp_const (1 : ℂ) : MemLp (fun _ : ℝ ↦ (1 : ℂ)) 2 μ)

theorem coordinate_derivative_class :
    coordinate_derivative_memLp.toLp (fun x : ℝ ↦ deriv (fun t : ℝ ↦ (t : ℂ)) x)=unit := by
  apply Lp.ext
  filter_upwards [coordinate_derivative_memLp.coeFn_toLp,unit_ae] with x hx hu
  rw [hx,hu,coordinate_deriv]

theorem integral_coordinate : (∫ x, (x : ℂ) ∂μ)=(1/2 : ℂ) := by
  change (∫ x in Ioo (0 : ℝ) 1,(x : ℂ))=(1/2 : ℂ)
  rw [← integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_ofReal]
  norm_num [integral_id]

theorem inner_derivative_coordinate : Hilbert.innerANNS unit coordinate=(1/2 : ℂ) := by
  rw [Hilbert.innerANNS,L2.inner_def]
  calc
    _=∫ x,(x : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [coordinate_ae,unit_ae] with x hx hu
      rw [hx,hu]
      simp
    _=_ := integral_coordinate

theorem inner_coordinate_formalAdjoint : Hilbert.innerANNS coordinate (-unit)=(-1/2 : ℂ) := by
  change inner ℂ (-unit) coordinate=(_ : ℂ)
  rw [inner_neg_left,← inner_conj_symm unit coordinate]
  change -(starRingEnd ℂ (Hilbert.innerANNS unit coordinate))=(_ : ℂ)
  rw [inner_derivative_coordinate]
  norm_num [map_ofNat]

theorem inner_mismatch : Hilbert.innerANNS unit coordinate ≠ Hilbert.innerANNS coordinate (-unit) := by
  rw [inner_derivative_coordinate,inner_coordinate_formalAdjoint]
  norm_num

/-- The actions on the single smooth test vector x already rule out adjointness. -/
theorem not_isFormalAdjoint (D S : Operator.Map H H)
    (hD : coordinate ∈ D.domain) (hS : coordinate ∈ S.domain)
    (hd : D ⟨coordinate,hD⟩=unit) (hs : S ⟨coordinate,hS⟩=-unit) :
    ¬ D.IsFormalAdjoint S := by
  intro h
  have he := h ⟨coordinate,hD⟩ ⟨coordinate,hS⟩
  rw [hd,hs] at he
  exact inner_mismatch (by simpa only [Hilbert.innerANNS,inner_conj_symm] using
    (congrArg (starRingEnd ℂ) he))

end ANNS.IntervalAdjoint
