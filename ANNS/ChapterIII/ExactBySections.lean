module

public import ANNS.ChapterIII.ComplexSecondCoherence

/-! # ANNS III.2.164. A section kernel and local lifts suffice for a quotient of sheaves of modules -/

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

variable {M N L : SheafOfModules.{0} (structureSheaf R)}

theorem epi_of_local (f : M ⟶ N) (h : ∀ (U : Opens R.space) (s : Sec N U)
    (x : R.space), x ∈ U → ∃ (V : Opens R.space) (j : V ≤ U), x ∈ V ∧
    ∃ t : Sec M V, f.val.app (op V) t = cut N j s) : Epi f := by
  apply (epi_iff_surjective_stalkMap (X := R.space.toTopCat) f).mpr
  intro p z
  obtain ⟨U,_,hp,s,rfl⟩ := smaller (M := N) (show p ∈ (⊤ : Opens R.space) from trivial) z
  obtain ⟨V,j,hv,t,ht⟩ := h U s p hp
  exact ⟨germ M hv t,(stalkMap_germ (X := R.space.toTopCat) _ p f V hv t).trans
    ((congrArg (germ N hv) ht).trans (germ_cut j hv s))⟩

theorem exact_of_sections (f : M ⟶ N) (g : N ⟶ L) (e : f ≫ g = 0)
    (h : ∀ (U : Opens R.space) (s : Sec N U), g.val.app (op U) s = 0 →
      ∃ t : Sec M U, f.val.app (op U) t = s) :
    (ShortComplex.mk f g e).Exact := by
  apply (exact_iff_stalkFunctor_map_exact (X := R.space.toTopCat) _).mpr
  intro p
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  obtain ⟨U,_,hp,s,rfl⟩ := smaller (M := N) (show p ∈ (⊤ : Opens R.space) from trivial) z
  have hh := (stalkMap_germ (X := R.space.toTopCat) _ p g U hp s).symm.trans
    (hz.trans (map_zero (germ L hp)).symm)
  obtain ⟨V,hv,j,k,hj⟩ := agree_near hp hp _ _ hh
  have he : g.val.app (op V) (cut N j s) = 0 :=
    (ConcreteCategory.congr_hom (g.val.naturality (homOfLE j).op) s).trans
      (hj.trans (map_zero (L.val.map (homOfLE k).op).hom))
  obtain ⟨t,ht⟩ := h V _ he
  exact ⟨germ M hv t,(stalkMap_germ (X := R.space.toTopCat) _ p f V hv t).trans
    ((congrArg (germ N hv) ht).trans (germ_cut j hv s))⟩

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
