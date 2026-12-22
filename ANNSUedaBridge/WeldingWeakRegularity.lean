module

public import ANNSUedaBridge.WeldingWeakDifference

/-! # ANNS III.3.11. Analytic difference on a plane domain via the Weyl lemma of III.2.176. -/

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

theorem SolvesOn.representative (a : SolvesOn f h D) (b : SolvesOn g h D)
    (o : IsOpen D) (i : IntegrableOn f D) (j : IntegrableOn g D) :
    ∃ w : ℂ → ℂ, AnalyticOnNhd ℂ w D ∧ (f - g) =ᵐ[volume.restrict D] w := by
  have t := ((integrable_indicator_iff o.measurableSet).mpr i).sub
    ((integrable_indicator_iff o.measurableSet).mpr j)
  obtain ⟨w,m,k⟩ := weyl o t (a.weak_local b o.measurableSet i j)
  refine ⟨w,m,?_⟩
  filter_upwards [k,ae_restrict_mem o.measurableSet] with z hz v
  simpa only [Pi.sub_apply,indicator_of_mem v] using hz

theorem SolvesOn.difference (a : SolvesOn f h D) (b : SolvesOn g h D)
    (o : IsOpen D) (i : IntegrableOn f D) (j : IntegrableOn g D) (s : IsOpen U)
    (c : ContinuousOn f (U ∩ D)) (k : ContinuousOn g D) :
    ∃ w : ℂ → ℂ, AnalyticOnNhd ℂ w D ∧ EqOn (w + g) f (U ∩ D) := by
  obtain ⟨w,v,t⟩ := a.representative b o i j
  have e : (f - g) =ᵐ[volume.restrict (U ∩ D)] w :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right t
  have u := Measure.eqOn_open_of_ae_eq e (s.inter o) (c.sub (k.mono inter_subset_right))
    (v.continuousOn.mono inter_subset_right)
  exact ⟨w,v,fun z hz => by rw [Pi.add_apply,← u hz,Pi.sub_apply,sub_add_cancel]⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
