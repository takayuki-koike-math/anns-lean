module

public import ANNS.ChapterIII.DefiningIdeal

/-! # ANNS III.2.28. Section membership is detected by all stalks, including outside the support -/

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

namespace DefiningIdeal

variable (J : DefiningIdeal R)

theorem germ_mem_iff (hx : x ∈ U) (s : Sections R.space U) :
    R.space.presheaf.germ U x hx s ∈ J.atPoint x ↔
      ∃ (V : Opens R.space) (i : V ⟶ U), x ∈ V ∧
        R.space.presheaf.map i.op s ∈ J.onOpen V := by
  rw [J.mem_atPoint]
  constructor
  · rintro ⟨V,hv,t,ht,e⟩
    obtain ⟨W,hw,i,j,h⟩ := R.space.presheaf.germ_eq x hv hx _ _ e
    exact ⟨W,j,hw,h ▸ J.res_mem i ht⟩
  · rintro ⟨V,i,hv,he⟩
    exact ⟨V,hv,_,he,R.space.presheaf.germ_res_apply i x hv s⟩

theorem germ_mem (hx : x ∈ U) {s : Sections R.space U} (hs : s ∈ J.onOpen U) :
    R.space.presheaf.germ U x hx s ∈ J.atPoint x :=
  (J.mem_atPoint _).mpr ⟨U,hx,s,hs,rfl⟩

theorem onOpen_iff (s : Sections R.space U) :
    s ∈ J.onOpen U ↔ ∀ x : U, R.space.presheaf.germ U x.val x.property s ∈ J.atPoint x.val := by
  refine ⟨fun hs x ↦ J.germ_mem x.property hs,fun h ↦ ?_⟩
  apply J.sub.isSheaf (X := op U) s
  intro x hx
  obtain ⟨V,i,hv,t⟩ := (J.germ_mem_iff hx s).mp (h ⟨x,hx⟩)
  exact ⟨V,i,t,hv⟩

def support : Set R.space := {x | J.atPoint x ≠ ⊤}

theorem mem_support : x ∈ J.support ↔ J.atPoint x ≠ ⊤ := Iff.rfl

theorem off_support (hx : x ∉ J.support) : J.atPoint x = ⊤ := not_not.mp hx

theorem closed : IsClosed J.support := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hu : R.space.presheaf.germ ⊤ x trivial 1 ∈ J.atPoint x := by
    rw [J.off_support hx]
    exact Submodule.mem_top
  obtain ⟨V,i,hv,ht⟩ := (J.germ_mem_iff trivial 1).mp hu
  rw [show R.space.presheaf.map i.op 1 = 1 from map_one (R.space.presheaf.map i.op).hom] at ht
  filter_upwards [V.isOpen.mem_nhds hv] with y hy
  have h := J.germ_mem hy ht
  rw [show R.space.presheaf.germ V y hy 1 = 1 from map_one (R.space.presheaf.germ V y hy).hom] at h
  exact fun hm ↦ hm ((Ideal.eq_top_iff_one _).mpr h)

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
