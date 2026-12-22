module

public import ANNS.ChapterIII.NadelSmoothCurrent
public import ANNS.ChapterIII.NadelDecreasingCurrent

/-! # ANNS III.2.134. Current lower bounds for increasing line metrics without curvature loss -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge CauchyRiemann
open Bundle
variable {V : X → Type} [∀ y,AddCommGroup (V y)] [∀ y,Module ℂ (V y)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
open Bidegree Bidegree.WithFrame DisplayProbe
open scoped TensorProduct
open HodgeVolume Atlas Atlas.Pure
open OneOne Bidegree.FiberHodge
open scoped ComplexOrder
open Matrix
variable {b : A.Pure n} (g : Fundamental.Metric b)
    {d : OpenPartialHomeomorph X (H n)} (hd : A.Admits ⟨n,d⟩)
    (hs : ∀ y,y ∈ d.source) (e : P.Frame ⊤)

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {s : P.SingularMetric} {a : ℕ → P.Metric} {ε : X → ℝ}

theorem weights_decrease (ha : IncreasesTo g a s) (D : P.Display)
    {y : X} (hy : y ∈ D.base) : Antitone fun j ↦ (a j).weight D y := by
  intro i j hij
  have h := Real.log_nonpos ((a j).ratio_pos (a i) y).le (ha.mono hij y)
  have ht : 0 ≤ (a j).ψ (a i) y := neg_nonneg.mpr h
  rw [HolBundle.Presentation.Metric.psi_apply _ _ D hy] at ht
  exact sub_nonneg.mp ht

theorem weights_converge (ha : IncreasesTo g a s) (D : P.Display) :
    ∀ᵐ z ∂volume.restrict (D.domain : Set _),
      Tendsto (fun j ↦ (a j).weight D (D.e.symm z)) atTop (𝓝 (s.weight D (D.e.symm z))) := by
  filter_upwards [ae_restrict_mem D.domain.isOpen.measurableSet,
    ae_in_display g D ha.limit] with z hz hl
  have hw := D.from_domain hz
  have ht := (hl.log (bundleWeight_pos _ s _).ne').neg.add_const ((a 0).weight D (D.e.symm z))
  have he := s.rebase_weight D (a 0) hw
  change (s.rebase (a 0)).correction _ + (a 0).weight D (D.e.symm z) = _ at he
  rw [bundleWeight,Real.log_exp,neg_neg,he] at ht
  refine ht.congr' (Eventually.of_forall fun j ↦ ?_)
  exact (congrArg (· + (a 0).weight D (D.e.symm z)) ((a 0).psi_apply (a j) D hw)).trans
    (sub_add_cancel _ _)

theorem lower_of_monotone (hc : Continuous ε) (hp : ∀ y,0 ≤ ε y)
    (ha : IncreasesTo g a s) (hh : ∀ i,SmoothCurvatureLower g (a i) ε) :
    SingularLower g s ε := by
  intro D
  apply Plurisubharmonic.Representation.TraceLower.of_decreasing
    (F := fun j ↦ (a j).weight D ∘ D.e.symm) (s.local_L1 D)
    (fun j ↦ ((a j).smooth_weight D).continuousOn.locallyIntegrableOn D.domain.isOpen.measurableSet)
    (fun _ hz ↦ weights_decrease g ha D (D.from_domain hz)) (weights_converge g ha D)
  intro j
  have he := lower_as_current g (a j) hc hp (hh j) D
  rwa [SingularMetric.smooth_weight] at he

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
