module

public import ANNS.ChapterII.LocalDRLine
public import ANNS.ChapterII.TopologicalComparisonCochains

/-! # ANNS II.3.65, II.3.73. The locally constant module on forgetting its scalars. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open OrderedCech OrderedCech.TopologicalComparison FunctionRegularity SheafModules
variable {X : TopCat.{0}} {U : Opens X}

theorem constant_locally (f : (localValues X ⊤).ring U) : IsLocallyConstant f.val := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨V,hx,i,h⟩ := local_scalar f x
  filter_upwards [(V.isOpen.preimage (show Continuous (Subtype.val : U → X) from continuous_subtypeVal)).mem_nhds
    (show x ∈ ((Subtype.val : U → X) ⁻¹' (V : Set X)) from hx)] with y hy
  exact h ⟨y.val,hy⟩

theorem constant_mem {f : U → ℂ} (hf : IsLocallyConstant f) : f ∈ (localValues X ⊤).ring U := by
  intro x
  let s := f ⁻¹' {f x}
  have hs : IsOpen s := IsLocallyConstant.iff_isOpen_fiber.mp hf (f x)
  let V : Opens X := ⟨Subtype.val '' s,U.isOpen.isOpenMap_subtypeVal _ hs⟩
  have hv : V ≤ U := by rintro _ ⟨y,_,rfl⟩; exact y.property
  refine ⟨V,⟨x,rfl,rfl⟩,homOfLE hv,fun _ ↦ f x,fun y ↦
    ⟨⟨trivial,Filter.Eventually.of_forall fun _ ↦ rfl⟩,?_⟩⟩
  obtain ⟨w,hw,he⟩ := y.property
  have e : w = (⟨y.val,hv y.property⟩ : U) := Subtype.ext he
  exact (show f w = f x from hw).symm.trans (congrArg f e)

def constantSections (U : Opens X) :
    (localValues X ⊤).ring U ≃+ (locallyConstant X ℂ).group U where
  toFun f := ⟨f.val,constant_locally f⟩
  invFun f := ⟨f.val,constant_mem f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def constantIso (X : TopCat.{0}) :
    (SheafOfModules.toSheaf (Coeff X)).obj (constants X) ≅ GX X ℂ where
  hom := ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (constantSections U.unop).toAddMonoidHom
            naturality := fun _ _ _ ↦ rfl }⟩
  inv := ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (constantSections U.unop).symm.toAddMonoidHom
            naturality := fun _ _ _ ↦ rfl }⟩
  hom_inv_id := by ext1; rfl
  inv_hom_id := by ext1; rfl

end ANNS.ChapterII.LocalDeRham
