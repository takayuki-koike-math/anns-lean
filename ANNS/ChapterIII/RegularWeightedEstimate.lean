module

public import ANNS.ChapterIII.RegularLocalVolume

/-! # ANNS III.2.96. Summable majorants on weighted charts. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
open Positivity Bidegree Bidegree.Frame
open scoped Matrix
variable {W : Set (H n →L[ℂ] H p)} {L : H n →L[ℂ] H p} {M : H p →L[ℂ] H n}
open Slicing MeasureTheory
open scoped ENNReal
variable {X Y : Type} {S : Set X} {T : Set Y} {π : X → Y} {w : X → ℂ} {c : ℂ}
open ComplexGeometry.AnalyticGeometry.Integration
open Atlas.Paired
variable {r : ℝ} {g : X → H n}
variable {ι : Type} {v : X → ℝ} {d : ℝ}
variable [TopologicalSpace X] {e : OpenPartialHomeomorph X (Model p)}
    {G : H p → H n} {D : Set X}
open OrientedAtlasIntegral
variable {e : ι → OpenPartialHomeomorph X (Model p)} {u : ι → X → ℝ}
  {P Q : ι → Model p → ℝ} {b : ι → Model p → ℂ} {M : ℝ}

/-- An integrable majorant on the disjoint union of the coordinate spaces. -/
structure Majorant (P : ι → Model p → ℝ) : Prop where
  nonneg : ∀ i z, 0 ≤ P i z
  finite : ∀ i, Integrable (P i) volume
  series : Summable (fun i => ∫ z, P i z)

namespace Majorant

theorem zero : Majorant (fun (_ : ι) (_ : Model p) => (0 : ℝ)) :=
  ⟨fun _ _ => le_rfl, fun _ => integrable_zero _ _ _, by simp⟩

theorem add (hp : Majorant P) (hq : Majorant Q) :
    Majorant (fun i z => P i z + Q i z) := by
  refine ⟨fun i z => add_nonneg (hp.nonneg i z) (hq.nonneg i z),
    fun i => (hp.finite i).add (hq.finite i), ?_⟩
  simp_rw [integral_add (hp.finite _) (hq.finite _)]
  exact hp.series.add hq.series

theorem scale (hp : Majorant P) (hm : 0 ≤ M) :
    Majorant (fun i z => M * P i z) := by
  refine ⟨fun i z => mul_nonneg hm (hp.nonneg i z),
    fun i => (hp.finite i).const_mul M, ?_⟩
  simp_rw [integral_const_mul]
  exact hp.series.mul_left M

theorem integral_bound (hp : Majorant P)
    (hf : ∀ i, IntegrableOn (b i) (e i).target volume)
    (hle : ∀ i z, z ∈ (e i).target → ‖b i z‖ ≤ P i z) (i : ι) :
    (∫ z in (e i).target, ‖b i z‖) ≤ ∫ z, P i z := by
  refine le_trans (setIntegral_mono_on (hf i).norm (hp.finite i).integrableOn
    (e i).open_target.measurableSet (hle i)) ?_
  exact setIntegral_le_integral (hp.finite i) (ae_of_all _ (hp.nonneg i))

theorem convergence (hp : Majorant P)
    (hf : ∀ i, IntegrableOn (b i) (e i).target volume)
    (hle : ∀ i z, z ∈ (e i).target → ‖b i z‖ ≤ P i z) :
    Summable (fun i => ∫ z in (e i).target, ‖b i z‖) ∧
      (∑' i, ∫ z in (e i).target, ‖b i z‖) ≤ ∑' i, ∫ z, P i z := by
  have hs : Summable (fun i => ∫ z in (e i).target, ‖b i z‖) := by
    refine hp.series.of_norm_bounded fun i => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hp.integral_bound hf hle i
  exact ⟨hs, hs.tsum_le_tsum (hp.integral_bound hf hle) hp.series⟩

end Majorant

end ANNS.ChapterIII.RegularIntegration
