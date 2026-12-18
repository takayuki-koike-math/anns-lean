module

public import ANNS.ChapterIII.Centers
public import ANNS.ChapterIII.ComplexLocalCompact

/-! # ANNS III.2.71. Modifications over the empty set and surjective open immersions are isomorphisms. -/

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

theorem onto_iso (φ : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion φ.val]
    (hs : Function.Surjective φ.val.base) : ∃ e : T ≅ R, e.hom = φ := by
  let i : R ⟶ R := 𝟙 R
  have hi : LocallyRingedSpace.IsOpenImmersion i.val := iso_open (Iso.refl R)
  obtain ⟨e,he⟩ := compare_open φ i (by rw [hs.range_eq]; exact Set.range_id.symm)
  change e.hom ≫ 𝟙 R = φ at he
  exact ⟨e,by rwa [Category.comp_id] at he⟩

theorem iso_of_empty (a : Over φ ∅) : ∃ e : T ≅ R, e.hom = φ := by
  have hi : LocallyRingedSpace.IsOpenImmersion (𝟙 T : T ⟶ T).val := iso_open (Iso.refl T)
  have h := a.away.test (𝟙 T) (by simp)
  rw [Category.id_comp] at h
  exact onto_iso _ a.onto

theorem iso_over (g : IsComplexSpace T) (h : IsComplexSpace R) (gr : Reduced T)
    (hr : Reduced R) (e : T ≅ R) : Over e.hom ∅ := by
  have hi : LocallyRingedSpace.IsOpenImmersion (𝟙 T : T ⟶ T).val := iso_open (Iso.refl T)
  refine ⟨g,h,gr,hr,(underlyingHomeo e).isProperMap,(underlyingHomeo e).surjective,
    empty_analytic _,?_,T,𝟙 T,hi,?_,by rw [Category.id_comp]; exact iso_open e⟩
  · rw [compl_empty,preimage_univ]
    exact dense_univ
  rw [compl_empty,preimage_univ]
  exact Set.range_id

theorem open_surjection (g : IsComplexManifold T) (h : IsComplexManifold R)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (hs : Function.Surjective i.val.base) :
    Over i ∅ := by
  obtain ⟨e,he⟩ := onto_iso i hs
  rw [← he]
  exact iso_over (example_2_31_i g) (example_2_31_i h)
    (Components.manifold_reduced g) (Components.manifold_reduced h) e

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
