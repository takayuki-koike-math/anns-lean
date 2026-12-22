module

public import ANNS.ChapterIII.NadelTopMass
public import ANNS.ChapterIII.NadelWeightedSolution

/-! # ANNS III.2.134. Scalar coefficients in a centered chart with a global frame -/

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
    {b : A.Pure (n+1)} (g : Fundamental.Metric b) (h : P.Metric)
    (hs : ∀ y,y ∈ c.e.source) (e : P.Frame ⊤)

/-- A simultaneous display of the centered coordinates and the chosen frame. -/
abbrev centeredDisplay : P.Inside ⊤ :=
  ⟨⟨⟨n+1,c.e⟩,c.admitted,⊤,e,⊤,fun {y} _ ↦ hs y,le_rfl⟩,le_rfl⟩

theorem display_domain {z : H (n+1)} :
    z ∈ (centeredDisplay c hs e).val.domain ↔ z ∈ c.e.target :=
  ⟨fun hz ↦ hz.1,fun hz ↦ ⟨hz,trivial⟩⟩

theorem toLp_volume {n : ℕ} :
    QuasiMeasurePreserving (space (Fin (n+1))) volume volume := by
  let e := space (Fin (n+1))
  let := e.isAddHaarMeasure_map volume
  refine ⟨e.continuous.measurable.aemeasurable,?_⟩
  rw [Measure.isAddLeftInvariant_eq_smul (Measure.map e volume) volume]
  exact Measure.smul_absolutelyContinuous

theorem canonical_weak {f : ∀ y,Fibre g h (n+1) 0 y}
    {F : H (centeredDisplay c hs e).val.dim → ℂ} (ha : AnalyticOnNhd ℂ F (centeredDisplay c hs e).val.domain)
    (he : F =ᵐ[volume.restrict ((centeredDisplay c hs e).val.domain : Set _)]
      fieldCoeff g h (centeredDisplay c hs e) f (canonicalSlot (n+1))) :
    WeakSolution (imageOpen c) (readCanonical g h (centeredDisplay c hs e) f ∘ parameter c) := by
  apply (weak_iff_analytic_representative (imageOpen c).isOpen).mpr
  refine ⟨F ∘ space (Fin (n+1)),fun z hz ↦ (ha _ ((display_domain c hs e).mpr hz)).comp
    ((space _).analyticAt z),?_⟩
  let a := centeredDisplay c hs e
  have he' := (toLp_volume (n := n)).ae ((ae_restrict_iff' a.val.domain.isOpen.measurableSet).mp he)
  apply (ae_restrict_iff' (imageOpen c).isOpen.measurableSet).mpr
  filter_upwards [he'] with z hz hi
  change F (space _ z) = fieldCoeff g h a f (canonicalSlot (n+1))
    (c.e (c.e.symm (space (Fin (n+1)) z)))
  rw [c.e.right_inv (show space (Fin (n+1)) z ∈ c.e.target from hi)]
  exact hz ((display_domain c hs e).mpr hi)

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
