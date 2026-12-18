module

public import ANNS.ChapterIII.ProperModification
public import ANNS.ChapterIII.AnalyticUnion

/-! # ANNS III.2.69. Composition over a common exceptional set and its inverse image. -/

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

theorem Over.dense_preimage (h : Over φ A) {D : Set R.space} (hd : Dense D) :
    Dense (φ.val.base ⁻¹' D) := by
  obtain ⟨L,i,hi,he,hf⟩ := h.away
  apply dense_iff_inter_open.mpr
  intro V hv hn
  obtain ⟨z,hz,ha⟩ := h.dense.inter_open_nonempty V hv hn
  obtain ⟨p,rfl⟩ := he.ge ha
  have hu : IsOpen ((i ≫ φ).val.base '' (i.val.base ⁻¹' V)) :=
    hf.base_open.isOpenMap _ (hv.preimage i.val.base.hom.continuous)
  obtain ⟨_,⟨q,hq,rfl⟩,hm⟩ := hd.inter_open_nonempty _ hu ⟨_,p,hz,rfl⟩
  exact ⟨i.val.base q,hq,hm⟩

variable {B : Set T.space} {C : Set R.space}

theorem Away.comp (g : Away ψ B) (f : Away φ A) (hc : AnalyticSubset R C)
    (ha : A ⊆ C) (hb : B ⊆ φ.val.base ⁻¹' C) :
    Away (ψ ≫ φ) C := by
  let U := above (ψ ≫ φ) hc
  let i := inclusion S U
  have hg := g.test i (fun p h ↦ p.property (hb h))
  have hf := f.test (i ≫ ψ) (fun p h ↦ p.property (ha h))
  refine ⟨_,i,OpenLift.incl_open _ _,OpenLift.incl_range S U,?_⟩
  rw [← Category.assoc]
  exact hf

theorem Over.comp (g : Over ψ B) (f : Over φ A) (hc : AnalyticSubset R C)
    (hd : Dense Cᶜ) (ha : A ⊆ C) (hb : B ⊆ φ.val.base ⁻¹' C) : Over (ψ ≫ φ) C :=
  ⟨g.source,f.target,g.sourceReduced,f.targetReduced,f.proper.comp g.proper,
    f.onto.comp g.onto,hc,g.dense_preimage (f.dense_preimage hd),g.away.comp f.away hc ha hb⟩

theorem Over.enlarge (f : Over φ A) (hc : AnalyticSubset R C)
    (hd : Dense Cᶜ) (ha : A ⊆ C) : Over φ C :=
  ⟨f.source,f.target,f.sourceReduced,f.targetReduced,f.proper,f.onto,hc,
    f.dense_preimage hd,_,inclusion T (above φ hc),OpenLift.incl_open _ _,
    OpenLift.incl_range _ _,f.away.test _ (fun p h ↦ p.property (ha h))⟩

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
