module

public import ANNS.ChapterIII.DenseParametrization

/-! # ANNS III.2.70. Removing the exceptional set leaves the full irreducible preimage on the common open. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension


abbrev incl (φ : T ⟶ R) (ha : AnalyticSubset R A) := inclusion T (above φ ha)

theorem Over.open_comp (f : Over φ A) :
    LocallyRingedSpace.IsOpenImmersion (incl φ f.analytic ≫ φ).val :=
  f.away.test (incl φ f.analytic) (fun p ↦ p.property)

theorem Over.range (f : Over φ A) : Set.range (incl φ f.analytic ≫ φ).val.base = Aᶜ := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩;exact z.property
  intro hx
  obtain ⟨y,rfl⟩ := f.onto x
  exact ⟨⟨y,hx⟩,rfl⟩

theorem Over.off_irreducible (f : Over φ A) (hb : AnalyticSubset R B)
    (hi : Components.Irreducible R B) (hn : ¬ B ⊆ A) :
    Components.Irreducible (T.restrict (above φ f.analytic))
      ((incl φ f.analytic ≫ φ).val.base ⁻¹' B) := by
  have := f.open_comp
  exact open_irreducible _ f.target hb hi f.analytic f.range hn

theorem Over.off_image (f : Over φ A) (B : Set R.space) :
    (incl φ f.analytic).val.base '' ((incl φ f.analytic ≫ φ).val.base ⁻¹' B) =
      φ.val.base ⁻¹' (B \ A) := by
  ext p
  exact ⟨fun ⟨z,hz,e⟩ ↦ e ▸ (show (incl φ f.analytic).val.base z ∈
    φ.val.base ⁻¹' (B \ A) from ⟨hz,z.property⟩),fun h ↦ ⟨⟨p,h.2⟩,h.1,rfl⟩⟩

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
