module

public import ANNS.ChapterIII.SiuIdentification

/-! # ANNS III.2.103. Siu decomposition of a closed semipositive (1,1)-current, ANNS (175) -/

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


/-- For every current, the potential class and the decomposition are both unique.
The only Siu-specific input is analyticity at positive rational thresholds.
The local-potential hypothesis is the local assertion from III.2.118.
Resolution is used solely to construct the integration currents of III.2.96. -/
theorem theorem_2_103 (input : DesingularizationInput)
    (hl : LocalPotentials h a C K) (hi : AnalyticInput h a C K)
    (hn : 0 < n) (hu : Positive h a C K U₀) : Result h a C K U₀ := by
  obtain ⟨_,hf⟩ := DivisorCurrent.family_exists h a C K input
  exact with_terms hl hi hn hu hf

theorem of_smooth_primes (hl : LocalPotentials h a C K) (hi : AnalyticInput h a C K)
    (hn : 0 < n) (hu : Positive h a C K U₀)
    (hs : ∀ P : Component R,IsComplexManifold (subspace R P.val)) : Result h a C K U₀ := by
  obtain ⟨_,hf⟩ := DivisorCurrent.family_of h a C K (fun P ↦ ⟨smooth_source (hs P)⟩)
  exact with_terms hl hi hn hu hf

theorem curve_family (h : IsComplexManifold R) (a : h.chart.atlas.Pure 1)
    (C : Centers h a) (K : CompactExhaustion R.space) :
    ∃ F : Family h a C K ((1-1)*2),Terms h a C K F := by
  apply DivisorCurrent.family_of
  intro P
  refine ⟨zero_source (example_2_31_i h) P.property.1 ?_⟩
  intro z
  rw [(DivisorCurrent.prime_dimension h a P).2 z,Nat.sub_self,Nat.cast_zero]

theorem on_curve {a : h.chart.atlas.Pure 1} {C : Centers h a}
    {T : Current h a C K} (hl : LocalPotentials h a C K) (hi : AnalyticInput h a C K)
    (hu : Positive h a C K T) : Result h a C K T := by
  obtain ⟨_,hf⟩ := curve_family h a C K
  exact with_terms hl hi Nat.one_pos hu hf

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
