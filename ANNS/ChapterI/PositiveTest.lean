module

public import ANNS.ChapterI.WirtingerCurrent
public import ANNS.ChapterI.SubmeanUnique

/-! # I.9.6 · testing semipositivity with real smooth compactly supported functions
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}
open scoped ContDiff Laplacian
open Radial TopologicalSpace
variable {Ω : Opens ℂ}

def complexTest (φ : RealTest Ω) : Test Ω :=
  TestFunction.postcompCLM Complex.ofRealCLM φ

theorem iDDbar_real (hv : LocallyIntegrableOn v Ω) (φ : RealTest Ω) :
    iDDbar Ω v (complexTest φ) = ((2 : ℂ)⁻¹ * ↑(∫ z,v z * Δ (⇑φ) z) : ℂ) := by
  have he (z : ℂ) : Δ (⇑(complexTest φ)) z = (Δ (⇑φ) z : ℂ) :=
    (φ.contDiff.contDiffAt.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).laplacian_CLM_comp_left
      (l := Complex.ofRealCLM)
  rw [iDDbar_apply hv,← integral_complex_ofReal]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp only [he,
    Complex.real_smul,Complex.ofReal_mul])

def SemiPositive (Ω : Opens ℂ) (v : ℂ → ℝ) : Prop :=
  ∀ φ : RealTest Ω,(∀ z,0 ≤ φ z) → 0 ≤ (iDDbar Ω v (complexTest φ)).re

theorem semiPositive_iff (hv : LocallyIntegrableOn v Ω) :
    SemiPositive Ω v ↔ ∀ φ : RealTest Ω,(∀ z,0 ≤ φ z) → 0 ≤ ∫ z,v z * Δ (⇑φ) z := by
  unfold SemiPositive
  refine forall_congr' fun φ ↦ imp_congr_right fun _ ↦ ?_
  rw [iDDbar_real hv,show (2 : ℂ)⁻¹ = ((2:ℝ)⁻¹ : ℝ) by push_cast;rfl,← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_nonneg_iff_of_pos_left (by positivity)

def Represents (Ω : Opens ℂ) (v : ℂ → ℝ) (u : ℂ → WithBot ℝ) : Prop :=
  SubharmonicOn u Ω ∧ u =ᵐ[volume.restrict Ω] fun x ↦ (v x : WithBot ℝ)

theorem Represents.unique {g : ℂ → WithBot ℝ}
    (hu : Represents Ω v u) (hg : Represents Ω v g) : EqOn u g Ω :=
  mini_exercise_9_6_unique Ω.isOpen hu.1 hg.1 (hu.2.trans hg.2.symm)

end ANNS.OneVariable
