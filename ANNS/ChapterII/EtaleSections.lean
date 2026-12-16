module

public import ANNS.ChapterII.EtaleGermCharts

/-! # ANNS II.3.57. Continuous sections are precisely locally represented families of germs -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology TopCat.Presheaf

namespace ANNS.ChapterII

universe u

namespace GermSpace

variable {X : TopCat.{u}} (F : X.Presheaf (Type u))

variable (U : Opens X) (σ : ∀ x : U, F.stalk x)

def sectionMap (x : U) : F.EtaleSpace := ⟨x,σ x⟩

theorem locally_represented (h : Continuous (sectionMap F U σ)) :
    (Sheafify.isLocallyGerm F).pred σ := by
  intro x
  obtain ⟨V,hx,s,hs⟩ := F.exists_germ_eq (σ x)
  let W : Opens X := ⟨Subtype.val '' (sectionMap F U σ ⁻¹' graph F V s),
    U.isOpen.isOpenMap_subtypeVal _ ((graph_open F V s).preimage h)⟩
  have hw : x.val ∈ W := ⟨x, ⟨hx,hs.symm⟩,rfl⟩
  have hU : W ≤ U := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have hV : W ≤ V := by rintro _ ⟨z,⟨hz,_⟩,rfl⟩; exact hz
  refine ⟨W,hw,homOfLE hU,F.map (homOfLE hV).op s,?_⟩
  rintro ⟨_,z,⟨hz,he⟩,rfl⟩
  exact he.trans (F.germ_res_apply (homOfLE hV) z.val _ s).symm

theorem section_continuous (h : (Sheafify.isLocallyGerm F).pred σ) :
    Continuous (sectionMap F U σ) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨V,hx,i,s,hs⟩ := h x
  let e := chart F V s (sectionMap F U σ x)
  have hc : ContinuousAt e.symm x.val := e.continuousAt_symm hx
  apply (hc.comp (continuous_subtypeVal.continuousAt (x := x))).congr
  filter_upwards [continuous_subtypeVal.continuousAt (x := x) (V.isOpen.mem_nhds hx)] with y hy
  change e.symm y.val = sectionMap F U σ y
  have hg : sectionMap F U σ y ∈ e.source := ⟨hy, hs ⟨y.val,hy⟩⟩
  exact e.left_inv hg

theorem continuous_iff :
    Continuous (sectionMap F U σ) ↔ (Sheafify.isLocallyGerm F).pred σ :=
  ⟨locally_represented F U σ, section_continuous F U σ⟩

end GermSpace

end ANNS.ChapterII
