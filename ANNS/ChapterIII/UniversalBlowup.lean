module

public import ANNS.ChapterIII.ExtremeIdeals

/-! # ANNS III.2.71. Blow-up by the universal property of the extended ideal. Reference [GM, §3] on p.441. -/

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

/-- The universal property in the category of complex spaces. The extension is
computed by the ideal of the pulled-back functions. This defines a predicate
on a morphism and does not postulate the existence of any such morphism. -/
structure BlowsUp (I : DefiningIdeal R) (φ : T ⟶ R) : Prop where
  source : IsComplexSpace T
  target : IsComplexSpace R
  invertible : Modules.Invertible (extendIdeal φ I).asModule
  universal : ∀ {S : LocRingSpC} (g : S ⟶ R), IsComplexSpace S →
    Modules.Invertible (extendIdeal g I).asModule → ∃! u : S ⟶ T, u ≫ φ = g

theorem BlowsUp.unique {π : S ⟶ R} (a : BlowsUp I φ) (b : BlowsUp I π) :
    ∃! e : T ≅ S, e.hom ≫ π = φ := by
  obtain ⟨u,hu,hu'⟩ := b.universal φ a.source a.invertible
  obtain ⟨v,hv,_⟩ := a.universal π b.source b.invertible
  have l : u ≫ v = 𝟙 T :=
    (a.universal φ a.source a.invertible).unique
      (by rw [Category.assoc,hv,hu]) (Category.id_comp _)
  have r : v ≫ u = 𝟙 S :=
    (b.universal π b.source b.invertible).unique
      (by rw [Category.assoc,hu,hv]) (Category.id_comp _)
  exact ⟨⟨u,v,l,r⟩,hu,fun e he ↦ Iso.ext (hu' e.hom he)⟩

theorem blowup_id (h : IsComplexSpace R) (hi : Modules.Invertible I.asModule) :
    BlowsUp I (𝟙 R) := by
  refine ⟨h,h,by rw [extend_id];exact hi,?_⟩
  intro S g _ _
  exact ⟨g,Category.comp_id _,fun v e ↦ (Category.comp_id v).symm.trans e⟩

theorem BlowsUp.iso_of_invertible (a : BlowsUp I φ) (hi : Modules.Invertible I.asModule) :
    ∃ e : T ≅ R, e.hom = φ := by
  obtain ⟨e,he,_⟩ := a.unique (blowup_id a.target hi)
  rw [Category.comp_id] at he
  exact ⟨e,he⟩

theorem BlowsUp.no_zero (h : BlowsUp (DefiningIdeal.zero R) φ) [Nonempty T.space] : False := by
  obtain ⟨y⟩ := ‹Nonempty T.space›
  have hi := h.invertible
  rw [extend_zero] at hi
  exact nonzero_stalk hi y (DefiningIdeal.zero_atPoint y)

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
