module

public import ANNS.ChapterIII.CompactPrincipalization

/-! # ANNS III.2.71. Formula (168) directly in terms of Cartier equations, without passing to global Weil components. -/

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

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

open Crossings Twist

/-- The vanishing set is evaluated using any local equation of the effective
Cartier divisor, so no choice of global irreducible decomposition is required. -/
theorem effective_iff_principalized :
    Principalized I φ ↔
      ∃! D : Cartier.Divisor T, ∃ hD : Effective D,
        extendIdeal φ I = ideal hD ∧ Simple T (Along.zeros (zeroFamily hD)) := by
  constructor
  · intro h
    obtain ⟨D,⟨hD,he⟩,hu⟩ := invertible_iff_cartier.mp h.invertible
    refine ⟨D,⟨hD,he,?_⟩,?_⟩
    · rw [← ideal_support,← he,extend_support]
      exact h.normal
    rintro E ⟨hE,he',_⟩
    exact hu E ⟨hE,he'⟩
  intro h
  obtain ⟨D,⟨hD,he,hs⟩,_⟩ := h
  rw [← ideal_support,← he,extend_support] at hs
  exact ⟨he.symm ▸ ideal_rank hD,hs⟩

theorem LogResolution.cartier (a : LogResolution I φ) :
    ∃! D : Cartier.Divisor T, ∃ hD : Effective D,
      extendIdeal φ I = ideal hD ∧ Simple T (Along.zeros (zeroFamily hD)) :=
  effective_iff_principalized.mp a.principal

theorem principalization_cartier (bm : PrincipalizationInput)
    (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (C : Set R.space) (hc : IsCompact C) :
    ∃ U : Opens R.space, C ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U),
      LogResolution (restrict I U) π ∧
        ∃! D : Cartier.Divisor T, ∃ hD : Effective D,
          extendIdeal π (restrict I U) = ideal hD ∧ Simple T (Along.zeros (zeroFamily hD)) := by
  obtain ⟨U,hu,T,π,b⟩ := bm.resolve h hi hn C hc
  exact ⟨U,hu,T,π,b,b.cartier⟩

theorem unit_log (h : IsComplexManifold R) : LogResolution (unitIdeal R) (𝟙 R) := by
  apply identity_resolution h (unit_invertible R)
  rw [unit_support]
  exact ⟨⟨⟨h,empty_analytic R,fun _ hx ↦ False.elim hx⟩,fun _ hx ↦ False.elim hx⟩,
    fun _ hb _ hx ↦ False.elim (hb.1.2.2 hx)⟩

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
