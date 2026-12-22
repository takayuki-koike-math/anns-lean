module

public import ANNS.ChapterIII.RegularMassEstimate
public import ANNS.ChapterIII.FrameWeight

/-! # ANNS III.2.96. Finiteness on a compact part of a regular chart. -/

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

theorem jac_continuous (L : H n →L[ℂ] H p) : Continuous (jac L) :=
  Complex.continuous_normSq.comp (ContinuousLinearMap.continuous_det.comp
    (continuous_const.clm_comp continuous_id))

theorem compact_integrable {U D : Set (Model p)} {u : Model p → ℝ}
    (hk : IsCompact D) (ho : IsOpen U)
    (hc : ContinuousOn u D) (hs : ∀ z ∈ U, u z ≠ 0 → z ∈ D) :
    IntegrableOn u U volume := by
  have h : Integrable (D.indicator u) volume := (integrable_indicator_iff hk.measurableSet).mpr (hc.integrableOn_compact hk)
  apply h.integrableOn.congr_fun _ ho.measurableSet
  intro z hz
  by_cases he : z ∈ D
  · exact indicator_of_mem he _
  exact (indicator_of_notMem he u).trans (not_not.mp (mt (hs z hz) he)).symm

namespace Sheet

variable (P : Sheet p S g)

structure BoundedWeight (v : X → ℝ) : Prop where
  cover : ∀ x ∈ S, v x ≠ 0 → x ∈ P.param '' P.domain
  nonneg : ∀ x ∈ S, 0 ≤ v x
  compact : ∃ D ⊆ P.domain, IsCompact D ∧ ContinuousOn P.frame D ∧
    ContinuousOn (v ∘ P.param) D ∧ ∀ z ∈ P.domain, v (P.param z) ≠ 0 → z ∈ D

variable {P}

theorem BoundedWeight.integrable (hv : P.BoundedWeight v)
    {f : (H p →L[ℂ] H n) → ℝ} (hf : Continuous f) :
    IntegrableOn (fun z => v (P.param z) * f (P.frame z)) P.domain volume := by
  obtain ⟨D,_,hk,hg,hw,hs⟩ := hv.compact
  refine compact_integrable hk P.isOpen (hw.mul (hf.comp_continuousOn hg)) ?_
  exact fun z hz h => hs z hz (left_ne_zero_of_mul h)

theorem BoundedWeight.accepts (hv : P.BoundedWeight v) : P.Accepts v :=
  ⟨hv.cover,hv.nonneg,fun L => hv.integrable (jac_continuous L)⟩

theorem BoundedWeight.finite (hv : P.BoundedWeight v) :
    IntegrableOn (P.density v) P.domain volume := hv.integrable J_continuous

end Sheet

end ANNS.ChapterIII.RegularIntegration

