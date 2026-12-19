module

public import ANNS.ChapterIII.SiuCurve
public import ANNS.ChapterIII.PotentialPatchCompatibility

/-! # ANNS III.2.103. Discharging local-potential existence by III.2.118 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Siu

open Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Weil (Component)
open ManifoldExteriorDerivative Atlas.Potential
open Integration.DivisorCurrent (Family Terms)
open scoped Manifold


variable {h a C K}
    {F G : Family h a C K ((n-1)*2)} {w v : Component R → ℝ}
    {U₀ V₀ W₀ : Current h a C K} {P Q : Component R}
variable {S S' : Global h.chart.atlas} {c : ℝ}


theorem positive_dimension (hu : Positive h a C K U₀) : 0 < n := by
  have := hu.pure.1
  omega

/-- In particular there is no need to assume the existence of psh potentials in III.2.102. -/
theorem unique_potential (hu : Positive h a C K U₀) :
    ∃! S,Represents h a C K U₀ S := by
  obtain ⟨S,hs⟩ := Localized.local_potentials h a C K U₀ hu
  exact ⟨S,hs,fun _ hs' ↦ hs'.unique hs⟩

theorem maximal_coefficient (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S)
    (ht : IsIntegral h a C K P.val (n-1) W₀) (hc : 0 ≤ c) :
    Positive h a C K (U₀ - (c:ℂ) • W₀) ↔ c ≤ divisorial h S P :=
  removable_iff (positive_dimension hu) (Localized.local_potentials _ _ _ _) hu hs ht hc

theorem with_given_terms (hi : AnalyticInput h a C K)
    (hu : Positive h a C K U₀) (hf : Terms h a C K F) : Result h a C K U₀ :=
  with_terms (Localized.local_potentials _ _ _ _) hi (positive_dimension hu) hu hf

theorem smooth_primes (hi : AnalyticInput h a C K) (hu : Positive h a C K U₀)
    (hs : ∀ P : Component R,IsComplexManifold (subspace R P.val)) : Result h a C K U₀ :=
  of_smooth_primes (Localized.local_potentials _ _ _ _) hi (positive_dimension hu) hu hs

/-- The only remaining inputs are the source of the integration currents and
analyticity at positive rational thresholds. -/
theorem theorem_2_103_of_analyticity (input : DesingularizationInput)
    (hi : AnalyticInput h a C K) (hu : Positive h a C K U₀) : Result h a C K U₀ :=
  theorem_2_103 input (Localized.local_potentials _ _ _ _) hi (positive_dimension hu) hu

/-- All inputs to (175) are proved on a curve. -/
theorem theorem_2_103_curve {a : h.chart.atlas.Pure 1} {C : Centers h a} {T : Current h a C K}
    (hu : Positive h a C K T) : Result h a C K T :=
  curve (Localized.local_potentials _ _ _ _) hu

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
