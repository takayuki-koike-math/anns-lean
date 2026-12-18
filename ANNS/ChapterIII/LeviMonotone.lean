module

public import ANNS.ChapterIII.LeviQuadratic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # ANNS III.2.85. Derivatives on increasing rays and strict positivity for a locally strictly convex increasing scalar function. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Chain

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic
open scoped ComplexOrder ComplexConjugate Matrix

variable {m n : ℕ} {U V : Set (H n)} {W : Set (H m)} {x y v : H n}
  {f g : H n → ℝ} {u w : H n → WithBot ℝ} {s t r ε : ℝ}

open Strict ANNS

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {F : H n → E} {χ : E → ℝ}

theorem ray_deriv {y : E} (hχ : DifferentiableAt ℝ χ y) (d : E) :
    deriv (fun t : ℝ ↦ χ (y+t • d)) 0 = fderiv ℝ χ y d := by
  have h : HasDerivAt (fun t : ℝ ↦ y+t • d) d 0 := by
    have hd := (hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id (0:ℝ)).smul_const d)
    change HasDerivAt (fun t : ℝ ↦ y+t • d) (0 + (1:ℝ) • d) 0 at hd
    simpa only [one_smul,zero_add] using hd
  have hg : DifferentiableAt ℝ χ (y+(0:ℝ) • d) := by simpa
  simpa only [Function.comp_def,zero_smul,add_zero] using (hg.hasFDerivAt.comp_hasDerivAt 0 h).deriv

theorem ray_nonneg [Preorder E] (ho : IsOpen Ω) (hm : MonotoneOn χ Ω) (y : E) (hy : y ∈ Ω)
    (hχ : DifferentiableAt ℝ χ y) (d : E) (h : Monotone (fun t : ℝ ↦ y+t • d)) :
    0 ≤ fderiv ℝ χ y d := by
  let V := (fun t : ℝ ↦ y+t • d) ⁻¹' Ω
  have hv : IsOpen V := ho.preimage (by fun_prop)
  have h0 : (0 : ℝ) ∈ V := by simpa [V]
  have he : MonotoneOn (fun t : ℝ ↦ χ (y+t • d)) V :=
    fun _ ha _ hb hab ↦ hm ha hb (h hab)
  rw [← ray_deriv hχ d,← derivWithin_of_mem_nhds (hv.mem_nhds h0)]
  exact he.derivWithin_nonneg

theorem monotone_deriv {I : Set ℝ} {q : ℝ → ℝ} (ho : IsOpen I) (hm : MonotoneOn q I)
    (ht : t ∈ I) : 0 ≤ deriv q t := by
  rw [← derivWithin_of_mem_nhds (ho.mem_nhds ht)]
  exact hm.derivWithin_nonneg

theorem positive_deriv {I : Set ℝ} {q : ℝ → ℝ} (ho : IsOpen I) (hm : MonotoneOn q I)
    (ht : t ∈ I) (h : 0 < deriv (deriv q) t) : 0 < deriv q t := by
  refine lt_of_le_of_ne (monotone_deriv ho hm ht) ?_
  intro he
  have hm' : IsLocalMin (deriv q) t := by
    filter_upwards [ho.mem_nhds ht] with y hy
    exact he.ge.trans (monotone_deriv ho hm hy)
  exact h.ne' hm'.deriv_eq_zero

end ANNS.ChapterIII.Plurisubharmonic.Chain
