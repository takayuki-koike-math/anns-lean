module

public import ANNS.ChapterIII.GermRelations

/-! # ANNS III.2.36. Coherence of the structure sheaf in terms of actual local rings -/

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

namespace QuotientCoherence

variable {I L N : Type} [Fintype I] [Fintype L] [Fintype N]

theorem germAt_res (i : V ≤ U) (hx : x ∈ V) (s : Sections R.space U) :
    germAt R hx (R.space.presheaf.map (homOfLE i).op s) = germAt R (i hx) s :=
  R.space.presheaf.germ_res_apply _ _ hx _

theorem equations (s : I → Sections R.space U) (i : V ≤ U) (b : I → Sections R.space V)
    (h : ∀ y (hy : y ∈ V), ∑ k, germAt R hy (b k) * germAt R (i hy) (s k) = 0) :
    ∑ k, b k * R.space.presheaf.map (homOfLE i).op (s k) = 0 := by
  apply TopCat.Presheaf.section_ext R.space.sheaf V
  intro y hy
  change germAt R hy (∑ k, b k * R.space.presheaf.map (homOfLE i).op (s k)) = germAt R hy 0
  simp only [map_sum,map_mul,germAt_res,map_zero,h y hy]

theorem of_local (h : ∀ (U : Opens R.space) (n : ℕ) (s : Fin n → Sections R.space U)
    (p : R.space), p ∈ U → LocalRelations R s p) : CoherentRing (structureSheaf R) := by
  refine ⟨(locallyFinitelyGenerated_iff _).mpr (Oka.SiteSections.unit_isFiniteType _),fun U n s ↦
    (relations_iff_uniform _).mpr ?_⟩
  intro p hp
  obtain ⟨V,i,hV,L,fl,G,hG⟩ := h U n s p hp
  refine ⟨V,i,hV,L,fl,G,fun l ↦ equations (R := R) s i (G l)
    (fun y hy ↦ (hG y hy).relations l),?_⟩
  intro y hy a ha
  have hh := (hG y hy).map (forgetStalk R y)
  have he := congrArg (unitStalk (structureSheaf R) y).symm ha
  simp only [map_sum,map_zero,map_smul] at he
  have eg {W : Opens R.space} (hw : y ∈ W) (s : Sections R.space W) :
      forgetStalk R y (germAt R hw s) = germR (structureSheaf R) hw s :=
    forgetStalk_germ hw s
  simp only [eg] at hh
  apply hh.spans a
  refine Eq.trans (Finset.sum_congr rfl (fun j _ ↦ ?_)) he
  exact congrArg (fun c ↦ a j * c) (unitStalk_germ (R := structureSheaf R) (i hy) (s j)).symm

theorem coherent_iff : CoherentRing (structureSheaf R) ↔
    ∀ (U : Opens R.space) (n : ℕ) (s : Fin n → Sections R.space U)
      (p : R.space), p ∈ U → LocalRelations R s p :=
  ⟨fun h _ _ s _ hp ↦ local_relations h s hp,of_local⟩

end QuotientCoherence

end ANNS.ChapterIII.ComplexGeometry
