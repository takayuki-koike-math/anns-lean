module

public import ANNS.ChapterII.DirectFine
public import ANNS.ChapterII.AcyclicResolution

/-! # ANNS II.3.102. Restriction of sheaves of modules to open subspaces -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.Modules

universe u
open SheafModules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {X : RingedSpace.{u}} (W : Opens X)

abbrev onRing := W.sheafRestrict.obj (ring X)

abbrev onMod := SheafOfModules.{u} (onRing W)

abbrev inc : TopCat.of W ⟶ X.toPresheafedSpace.carrier := TopCat.ofHom ⟨_, continuous_subtypeVal⟩

theorem isOpen_inc : Topology.IsOpenEmbedding (inc W).hom := W.isOpenEmbedding'

abbrev ambient := (isOpen_inc W).isOpenMap.functor

instance ambient_continuous : (ambient W).IsContinuous (Opens.grothendieckTopology W)
    (Opens.grothendieckTopology X) := (isOpen_inc W).functor_isContinuous

def onOpen : Mod X ⥤ onMod W := by
  exact SheafOfModules.pushforward (F := ambient W) (R := ring X) (𝟙 _)

instance onOpen_additive : (onOpen W).Additive where
  map_add := by intros; rfl

instance onOpen_left : PreservesFiniteLimits (onOpen W) := by
  let α : onRing W ⟶ ((ambient W).sheafPushforwardContinuous _ _ _).obj (ring X) := 𝟙 _
  let := (SheafOfModules.pullbackPushforwardAdjunction.{u} α).isRightAdjoint
  change PreservesFiniteLimits (SheafOfModules.pushforward.{u} α)
  infer_instance

theorem onOpen_flabby {A : Mod X} (ha : IsFlabby (ring X) A) :
    IsFlabby (X := TopCat.of W) (onRing W) ((onOpen W).obj A) := by
  rw [isFlabby_iff_restrictions_surjective] at *
  intro U V j
  exact ha _ _ ((ambient W).map (homOfLE j)).le

/-- Every open in an ambient image comes from a smaller open of the subspace. -/
theorem ambient_subopen {U : Opens W} {V : Opens X} (h : V ≤ (ambient W).obj U) :
    ∃ B : Opens W, B ≤ U ∧ (ambient W).obj B = V := by
  let B := (Opens.map (inc W)).obj V
  refine ⟨B,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := h hx
    have e : y = x := Subtype.ext he
    exact e ▸ hy
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      obtain ⟨y,_,he⟩ := h hx
      exact ⟨y,show (inc W) y ∈ V from he.symm ▸ hx,he⟩

instance onOpen_epi : (onOpen W).PreservesEpimorphisms where
  preserves {A B} g hg := by
    apply (epi_iff_local_lifting (X := TopCat.of W) (onRing W) _).mpr
    intro U s x hx
    have hm : (inc W) x ∈ (ambient W).obj U := ⟨x,hx,rfl⟩
    obtain ⟨V,hV,t,ht,he⟩ := local_lift_of_epi (ring X) g _ s _ hm
    obtain ⟨D,hD,rfl⟩ := ambient_subopen W hV
    refine ⟨D,hD,⟨t,he⟩,?_⟩
    obtain ⟨y,hy,hyx⟩ := ht
    have e : y = x := Subtype.ext hyx
    exact e ▸ hy

instance onOpen_right : PreservesFiniteColimits (onOpen W) := by
  let := CategoryTheory.Functor.preservesHomology_of_preservesEpis_and_kernels (onOpen W)
  exact (onOpen W).preservesFiniteColimits_of_preservesHomology

end ANNS.ChapterII.Ringed.Modules
