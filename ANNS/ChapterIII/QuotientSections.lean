module

public import ANNS.ChapterIII.KernelQuotient
public import Mathlib.Topology.Sheaves.Sheafify

/-! # ANNS III.2.8(ii). Local lifts and the sheafification of the ring quotient -/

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

/-- Surjectivity only after shrinking the open set. -/
def HasLocalLifts : Prop :=
  ∀ U : Opens X, ∀ s : G.obj (op U), ∀ x ∈ U, ∃ (V : Opens X) (i : V ≤ U), x ∈ V ∧
    ∃ t : F.obj (op V), φ.app (op V) t = G.map (homOfLE i).op s

theorem on_stalk (h : HasLocalLifts φ) (x : X) :
    IsIso ((stalkFunctor CommRingCat x).map (lift φ)) := by
  refine (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨stalkFunctor_map_injective_of_app_injective (injective φ) x,?_⟩
  intro y
  obtain ⟨U,hx,s,rfl⟩ := G.exists_germ_eq y
  obtain ⟨V,i,hv,t,ht⟩ := h U s x hx
  refine ⟨(presheaf φ).germ V x hv ((project φ).app (op V) t),?_⟩
  rw [stalkFunctor_map_germ_apply]
  change G.germ V x hv (φ.app (op V) t) = _
  rw [ht,G.germ_res_apply (homOfLE i)]

abbrev sheaf : X.Sheaf CommRingCat.{0} :=
  (presheafToSheaf (Opens.grothendieckTopology X) CommRingCat.{0}).obj (presheaf φ)

abbrev mk : F ⟶ (sheaf φ).obj :=
  project φ ≫ toSheafify (Opens.grothendieckTopology X) (presheaf φ)

variable {B : X.Sheaf CommRingCat.{0}} (f : F ⟶ B.obj)

def descend : sheaf f ⟶ B :=
  ObjectProperty.homMk (sheafifyLift _ (lift f) B.property)

theorem descend_mk : mk f ≫ (descend f).hom = f := by
  change (project f ≫ toSheafify _ _) ≫ sheafifyLift _ _ _ = _
  rw [Category.assoc,toSheafify_sheafifyLift,factor]

theorem descend_iso (h : HasLocalLifts f) : IsIso (descend f) := by
  apply (isIso_iff_stalkFunctor_map_iso _).mpr
  intro x
  let i := toSheafify (Opens.grothendieckTopology X) (presheaf f)
  let T := stalkFunctor CommRingCat x
  have : IsIso (T.map i) := stalkFunctor_map_unit_toSheafify_isIso x _ _
  have : IsIso (T.map i ≫ T.map (descend f).hom) := by
    rw [← T.map_comp,show i ≫ (descend f).hom = lift f from toSheafify_sheafifyLift _ _ _]
    exact on_stalk f h x
  exact IsIso.of_isIso_comp_left (T.map i) (T.map (descend f).hom)

def comparison (h : HasLocalLifts f) : sheaf f ≅ B :=
  letI := descend_iso f h
  asIso (descend f)

end ANNS.ChapterIII.ComplexGeometry.RingQuotient
