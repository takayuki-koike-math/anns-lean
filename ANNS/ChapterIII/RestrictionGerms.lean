module

public import ANNS.ChapterIII.QuotientSections

/-! # ANNS III.2.8(ii). Germs in the kernel of a ring sheaf homomorphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry.RingQuotient

open AlgebraicGeometry ANNS.ChapterII.Ringed TopCat.Presheaf Filter
open scoped Topology Classical

variable {X Y : TopCat.{0}} {F G : X.Presheaf CommRingCat.{0}} (φ : F ⟶ G)

theorem germ_surjective (h : HasLocalLifts φ) (x : X) :
    Function.Surjective ((stalkFunctor CommRingCat x).map φ) := by
  intro y
  obtain ⟨U,hx,s,rfl⟩ := G.exists_germ_eq y
  obtain ⟨V,i,hv,t,ht⟩ := h U s x hx
  refine ⟨F.germ V x hv t,?_⟩
  rw [stalkFunctor_map_germ_apply,ht,G.germ_res_apply (homOfLE i)]

theorem germ_kernel (x : X) (z : F.stalk x) :
    (stalkFunctor CommRingCat x).map φ z = 0 ↔
      ∃ (U : Opens X) (hx : x ∈ U) (s : F.obj (op U)),
        s ∈ ker φ (op U) ∧ F.germ U x hx s = z := by
  constructor
  · intro hz
    obtain ⟨U,hx,s,rfl⟩ := F.exists_germ_eq z
    rw [stalkFunctor_map_germ_apply] at hz
    have he : G.germ U x hx (φ.app (op U) s) = G.germ U x hx 0 := hz.trans
      (map_zero (G.germ U x hx).hom).symm
    obtain ⟨W,hw,i,j,hij⟩ := G.germ_eq x hx hx _ _ he
    refine ⟨W,hw,F.map i.op s,?_,F.germ_res_apply i x hw s⟩
    change φ.app (op W) (F.map i.op s) = 0
    exact (ConcreteCategory.congr_hom (φ.naturality i.op) s).trans
      (hij.trans (map_zero (G.map j.op).hom))
  · rintro ⟨U,hx,s,hs,rfl⟩
    change φ.app (op U) s = 0 at hs
    rw [stalkFunctor_map_germ_apply,hs]
    exact map_zero (G.germ U x hx).hom

end ANNS.ChapterIII.ComplexGeometry.RingQuotient
