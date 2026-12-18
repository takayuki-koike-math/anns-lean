module

public import ANNS.ChapterIII.DenseRegularOpen
public import ANNS.ChapterIII.IrreducibleClosedSpace

/-! # ANNS III.2.70. Restricting an irreducible analytic set to the complement of a proper analytic subset. -/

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


theorem dense_map (h : IsComplexSpace R) (ha : AnalyticSubset R A)
    (hi : Components.Irreducible R A) (hb : AnalyticSubset R B) (hne : ¬ A ⊆ B) :
    ∃ (S : LocRingSpC) (f : S ⟶ R), Branches.GloballyIrreducible S ∧
      range f.val.base ⊆ Bᶜ ∧ closure (range f.val.base) = A := by
  let K := vanishing R A
  obtain ⟨hs,hk,hr,_⟩ := Reduction.canonical h ha
  have hn : K.inclusionMap.val.base ⁻¹' B ≠ univ := by
    intro he
    rw [← hs,← K.inclusion_range] at hne
    exact hne (by rintro _ ⟨z,rfl⟩;exact he.ge (mem_univ z))
  obtain ⟨U,hu,hd,_,hi'⟩ := dense_regular hk hr ((canonical_iff h ha).mpr hi)
    (analytic_preimage hb K.inclusionMap) hn
  refine ⟨_,inclusion K.object U ≫ K.inclusionMap,hi',?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact hu z.property
  have e : range (inclusion K.object U ≫ K.inclusionMap).val.base =
      K.j '' U.carrier :=
    Set.ext fun _ ↦ ⟨fun ⟨z,hz⟩ ↦ ⟨z.val,z.property,hz⟩,fun ⟨z,hz,e⟩ ↦ ⟨⟨z,hz⟩,e⟩⟩
  rw [e]
  refine Eq.trans ?_ (K.inclusion_range.trans hs)
  apply le_antisymm
  · exact closure_minimal (image_subset_range _ _) K.inclusion_closed.isClosed_range
  rintro _ ⟨z,rfl⟩
  exact image_closure_subset_closure_image K.j.hom.continuous ⟨z,hd z,rfl⟩

theorem open_irreducible (i : T ⟶ R) [hi : LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (ha : AnalyticSubset R A) (hir : Components.Irreducible R A)
    (hb : AnalyticSubset R B) (e : range i.val.base = Bᶜ) (hn : ¬ A ⊆ B) :
    Components.Irreducible T (i.val.base ⁻¹' A) := by
  obtain ⟨L,f,hf,hb',he⟩ := dense_map h ha hir hb hn
  let s := hb'.trans e.ge
  let g := OpenLift.factor i f s
  have eq : i.val.base '' range g.val.base = range f.val.base := by
    rw [← range_comp]
    change range (g ≫ i).val.base = _
    rw [show g ≫ i = f from OpenLift.factor_comp i f s]
  have hh := irred_closure (range_irreducible g hf)
  have emb : Topology.IsEmbedding i.val.base := hi.base_open.isEmbedding
  rwa [emb.closure_eq_preimage_closure_image,eq,he] at hh

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
