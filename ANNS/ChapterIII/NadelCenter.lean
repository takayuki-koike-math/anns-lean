module

public import ANNS.ChapterIII.MultiplierMaximal
public import ANNS.ChapterIII.ChartProbe
public import Oka.Transport

/-! # ANNS III.2.134. Euclidean coordinates for a centered chart of arbitrary positive dimension -/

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

open PointBlowup AnalyticGeometry.Modification Hardy Oka.HolGerm Oka.Grauert.Cut VanishingOrder
open Oka (HolGerm)
open scoped Weierstrass
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X}
    {U : Opens X} {n : ℕ} (c : Center A x n)

abbrev model (n : ℕ) := W (Fin (n+1))

def parameter : model n → X := c.e.symm ∘ space (Fin (n+1))

theorem parameter_tendsto : Tendsto (parameter c) (𝓝 0) (𝓝 x) := by
  have h : Tendsto c.e.symm (𝓝 0) (𝓝 x) := by
    simpa only [ContinuousAt,c.origin] using c.e.continuousAt_symm c.target
  exact h.comp (linear_tendsto_zero _)

def centeredEquiv : LocalRing A.object x ≃+* HolGerm (model n) :=
  (chartEquiv c).trans (linearEquiv (space (Fin (n+1))))

theorem in_coordinates (hx : x ∈ U) (s : A.Ring U) :
    AnalyticAt ℂ (Atlas.extend s ∘ parameter c) 0 :=
  ((chartProbe c).good _ (Atlas.extend_good s hx)).comp_of_eq
    ((space (Fin (n+1))).analyticAt 0) (map_zero _)

theorem centered_germ (hx : x ∈ U) (s : A.Ring U) :
    centeredEquiv c (A.object.space.presheaf.germ U x hx s) =
      ofFun _ (in_coordinates c hx s) := by
  change linearEquiv _ ((chartProbe c).probe
    (QuotientCoherence.germAt A.object (U := U) hx s)) = _
  rw [TestMap.probe_germ (chartProbe c) (D := U) hx s]
  rfl

theorem centered_power (z : LocalRing A.object x) (d : ℕ) :
    centeredEquiv c z ∈ maximal (model n) ^ d ↔
      z ∈ IsLocalRing.maximalIdeal (LocalRing A.object x) ^ d := by
  let e := centeredEquiv c
  have h : Ideal.comap e (maximal (model n)) =
      IsLocalRing.maximalIdeal (LocalRing A.object x) := by
    apply Ideal.ext
    intro w
    rw [Ideal.mem_comap,show maximal (model n) = IsLocalRing.maximalIdeal _ from
      Weierstrass.maximal_eq_ker.symm]
    change ¬ IsUnit (e w) ↔ ¬ IsUnit w
    apply not_congr
    exact ⟨fun hw ↦ (e.symm_apply_apply w) ▸ hw.map e.symm,fun hw ↦ hw.map e⟩
  change z ∈ Ideal.comap e (maximal (model n) ^ d) ↔ _
  rw [← Ideal.map_symm,Ideal.map_pow,Ideal.map_symm,h]

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
