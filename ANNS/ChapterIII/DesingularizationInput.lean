module

public import ANNS.ChapterIII.TowerStabilization
public import ANNS.ChapterIII.CompactPrincipalization

/-! # ANNS III.2.72. The external desingularization input, [BM1, Theorem 1.6] and [Wl, Theorem 2.0.1 and §4.3]. -/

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

open Reduction

/-- The desingularization construction for abstract reduced spaces. We take its
smooth output and the locally finite tower as input, without assuming SNC for
the preimage of the singular locus. -/
def DesingularizationInput : Prop :=
  ∀ R : LocRingSpC, IsComplexSpace R → Reduced R →
    ∃ (T : LocRingSpC) (ρ : T ⟶ R), IsComplexManifold T ∧ Nonempty (Tower ρ (singular R))

def smoothOpen (R : LocRingSpC) : Opens R.space := ⟨regular R,regular_open R⟩

theorem dense_outside (h : IsComplexSpace R) (hr : Reduced R) : Dense (singular R)ᶜ := by
  rw [singular_eq,compl_compl]
  exact (theorem_2_52 h).2.2 hr

theorem iso_regular (a : Over φ (singular R)) : IsoOver φ (smoothOpen R) :=
  iso_on a (fun _ h hs ↦ hs h)

theorem remark_2_72 (bm : DesingularizationInput) (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (T : LocRingSpC) (ρ : T ⟶ R), IsComplexManifold T ∧ Over ρ (singular R) ∧
      IsoOver ρ (smoothOpen R) ∧ ∃ b : Tower ρ (singular R), ∀ U : Opens R.space,
        IsCompact (closure (U : Set R.space)) →
          {n : ℕ | ¬ IsoOver (b.edge n) (preOpen (b.initial n) U)}.Finite := by
  obtain ⟨T,ρ,g,⟨b⟩⟩ := bm R h hr
  have a := b.modification (theorem_2_52 h).2.1 (dense_outside h hr)
  exact ⟨T,ρ,g,a,iso_regular a,b,fun _ hu ↦ b.locally_finite hu⟩

theorem finite_desingularization (bm : DesingularizationInput)
    (h : IsComplexSpace R) (hr : Reduced R) (hc : IsCompact (singular R)) :
    ∃ (T : LocRingSpC) (ρ : T ⟶ R) (m : ℕ), IsComplexManifold T ∧ Over ρ (singular R) ∧
      Steps ρ (singular R) m := by
  obtain ⟨T,ρ,g,⟨b⟩⟩ := bm R h hr
  obtain ⟨m,e⟩ := b.compact hc
  exact ⟨T,ρ,m,g,e.over (theorem_2_52 h).2.1 (dense_outside h hr),e⟩

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
