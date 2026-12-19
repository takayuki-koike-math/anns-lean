module

public import ANNS.ChapterIII.DivisorIntegral

/-! # ANNS III.2.98. Existence, uniqueness and additivity, including all divisors on curves -/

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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

namespace DivisorCurrent

open Weil (Divisor Component Effective meeting on_compact)
open ManifoldExteriorDerivative
open scoped BoundedContinuousFunction

theorem of_active_sources (D : Divisor R)
    (hs : ∀ P : Component R,D.val P ≠ 0 → Nonempty (Source R P.val)) :
    ∃! T₀, IsDivisorIntegral h a C K D T₀ := by
  obtain ⟨F,hf⟩ := active_of h a C K D hs
  exact ⟨_,hf.isDivisorIntegral,fun _ hu ↦ hu.unique hf.isDivisorIntegral⟩

theorem smooth (D : Divisor R)
    (hs : ∀ P : Component R,D.val P ≠ 0 → IsComplexManifold (subspace R P.val)) :
    ∃! T₀, IsDivisorIntegral h a C K D T₀ :=
  of_active_sources h a C K D fun P hp ↦ ⟨smooth_source (hs P hp)⟩

theorem small (hn : n ≤ 1) (D : Divisor R) :
    ∃! T₀, IsDivisorIntegral h a C K D T₀ := by
  apply of_active_sources
  intro P _
  refine ⟨zero_source (example_2_31_i h) P.property.1 ?_⟩
  intro z
  rw [(prime_dimension h a P).2 z,show n-1 = 0 by omega,Nat.cast_zero]

/-- A single additive map on Weil divisors. For the general existence assertion,
the only resolution hypothesis is that of III.2.72. -/
theorem hom_of_family {F : Family h a C K ((n-1)*2)} (hf : Terms h a C K F) :
    ∃! L : Divisor R →+ StrongDual ℂ (Test h a C K ((n-1)*2)),
      ∀ D,IsDivisorIntegral h a C K D (L D) := by
  refine ⟨F.hom,fun D ↦ (hf.active D).isDivisorIntegral,?_⟩
  intro L hL
  exact AddMonoidHom.ext (fun D ↦ (hL D).unique (hf.active D).isDivisorIntegral)

theorem remark_2_98_hom (input : DesingularizationInput) :
    ∃! L : Divisor R →+ StrongDual ℂ (Test h a C K ((n-1)*2)),
      ∀ D,IsDivisorIntegral h a C K D (L D) := by
  obtain ⟨_,hf⟩ := family_exists h a C K input
  exact hom_of_family h a C K hf

theorem remark_2_98 (input : DesingularizationInput) (D : Divisor R) :
    ∃! T₀, IsDivisorIntegral h a C K D T₀ := by
  obtain ⟨_,hl,_⟩ := remark_2_98_hom h a C K input
  exact ⟨_,hl D,fun _ hu ↦ hu.unique (hl D)⟩

end DivisorCurrent

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
