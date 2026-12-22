module

public import ANNSUedaBridge.WeldingWeakCauchy

/-! # ANNS III.3.11. Localization and weak holomorphicity of differences. -/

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

theorem CR₂_support (F : ℂ → ℂ) (z : ℂ) (a : z ∉ tsupport F) : CR₂ F z = 0 := by
  have i := notMem_tsupport_iff_eventuallyEq.mp a
  rw [CR₂,i.fderiv_eq]
  simp

theorem SolvesOn.change_left (a : SolvesOn f g D) (e : EqOn h f D) : SolvesOn h g D := by
  intro F c b r
  rw [← a _ c b r]
  apply integral_congr_ae
  filter_upwards with z
  by_cases j : z ∈ D
  · rw [e j]
  rw [CR₂_support _ _ (fun i => j (r i)),mul_zero,mul_zero]

theorem SolvesOn.weak_sub (a : SolvesOn f h D) (b : SolvesOn g h D)
    (i : Integrable f) (j : Integrable g) : Weak D (f - g) := by
  intro u c k l
  have t : ContDiff ℝ ∞ (Complex.ofReal ∘ u) := Complex.ofRealCLM.contDiff.comp c
  have r : support (Complex.ofReal ∘ u) ⊆ support u :=
    fun z hz h => hz (by simp [h])
  have m := (a _ t (k.mono r) ((closure_mono r).trans l)).trans
    (b _ t (k.mono r) ((closure_mono r).trans l)).symm
  simp_rw [CR₂_real c] at m
  simp only [Pi.sub_apply,sub_mul,integral_sub (grad_int i c k) (grad_int j c k),m,sub_self]

theorem SolvesOn.weak_local (a : SolvesOn f h D) (b : SolvesOn g h D)
    (u : MeasurableSet D) (i : IntegrableOn f D) (j : IntegrableOn g D) :
    Weak D (D.indicator f - D.indicator g) :=
  (a.change_left (h:=D.indicator f) (fun _ hy => indicator_of_mem hy f)).weak_sub (b.change_left (h:=D.indicator g) (fun _ hy => indicator_of_mem hy g))
    ((integrable_indicator_iff u).mpr i) ((integrable_indicator_iff u).mpr j)

end Welding
end
end ANNS.ChapterIII.Dynamics
