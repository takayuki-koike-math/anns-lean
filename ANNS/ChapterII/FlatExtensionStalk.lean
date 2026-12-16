module

public import ANNS.ChapterII.FlatExtensionConstants

/-! # ANNS II.3.117. Identifying the inverse image of the locally constant sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.Trace

universe u

variable {X : TopCat.{u}} (Z : Set X) (G : Type u) [AddCommGroup G]

open TopologicalComparison


open TopCat.Presheaf

def constStalk (X : TopCat.{u}) (x : X) (a : G) : stalk (C := AddCommGrpCat.{u}) (X := X) (GX X G).obj x :=
  germ (GX X G).obj ⊤ x trivial ⟨fun _ ↦ a,IsLocallyConstant.const a⟩

theorem constStalk_bijective (X : TopCat.{u}) (x : X) : Function.Bijective (constStalk G X x) := by
  constructor
  · intro a b h
    unfold constStalk at h
    obtain ⟨U,hx,_,_,e⟩ := germ_eq (GX X G).obj x trivial trivial _ _ h
    exact congrArg (eval G (W := U) ⟨x,hx⟩) e
  · intro t
    obtain ⟨U,hx,s,rfl⟩ := exists_germ_eq (GX X G).obj t
    let a := s.val ⟨x,hx⟩
    let B := s.val ⁻¹' {a}
    have hb : IsOpen B := IsLocallyConstant.iff_isOpen_fiber.mp s.property a
    let D : Opens X := ⟨Subtype.val '' B,U.isOpen.isOpenMap_subtypeVal _ hb⟩
    have hd : x ∈ D := ⟨⟨x,hx⟩,rfl,rfl⟩
    have du : D ≤ U := by rintro _ ⟨y,_,rfl⟩; exact y.property
    refine ⟨a,germ_ext (GX X G).obj D hd (homOfLE le_top) (homOfLE du) ?_⟩
    apply Subtype.ext
    funext y
    obtain ⟨⟨w,hw⟩,h,rfl⟩ := y.property
    exact (show s.val ⟨y.val,hw⟩ = a from h).symm

theorem stalk_trace_bijective (z : Z) :
    Function.Bijective ((stalkFunctor AddCommGrpCat.{u} (X := TopCat.of Z) z).map
      (traceMap Z G).hom) := by
  let L := (stalkFunctor AddCommGrpCat.{u} (X := TopCat.of Z) z).map (traceMap Z G).hom
  let i := (onStalk Z (GX X G) z).hom
  let e : G → stalk (C := AddCommGrpCat.{u}) (X := TopCat.of Z) (inv Z (GX X G)).obj z := fun a ↦ i (constStalk G X z.val a)
  have he : Function.Bijective e :=
    ((ConcreteCategory.isIso_iff_bijective i).mp inferInstance).comp
      (constStalk_bijective G X z.val)
  have k : L ∘ e = constStalk G (TopCat.of Z) z := by
    funext a
    unfold e i L constStalk
    rw [Function.comp_apply,onStalk_germ,stalkFunctor_map_germ_apply,traceMap_apply]
    rfl
  have h : Function.Bijective (L ∘ e) := k.symm ▸ constStalk_bijective G (TopCat.of Z) z
  exact (Function.Bijective.of_comp_iff _ he).mp h

instance traceMap_iso : IsIso (traceMap Z G) := by
  have : ∀ z : TopCat.of Z, IsIso ((stalkFunctor AddCommGrpCat.{u} z).map
      (traceMap Z G).hom) :=
    fun z ↦ (ConcreteCategory.isIso_iff_bijective _).mpr (stalk_trace_bijective Z G z)
  exact isIso_of_stalkFunctor_map_iso (traceMap Z G)

def traceIso : inv Z (GX X G) ≅ GX (TopCat.of Z) G := asIso (traceMap Z G)

end ANNS.ChapterII.OrderedCech.Comparison.Trace
