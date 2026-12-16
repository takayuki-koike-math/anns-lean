module

public import Oka.OnSubset

/-! Restriction to S makes weak functions along S a module over the reduced structure sheaf on Z. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Intrinsic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]
open AnalyticSheaf SiteSections Third
variable (E) (Z S : Set X)

variable (h : S ⊆ Z)
local notation "𝒪" => structureOn E Z

def act (U : Opens Z) : WeakSection E Z Z U →+* WeakSection E Z S U where
  toFun s := ⟨fun x hs => s.val x ⟨h hs.down⟩,by
    obtain ⟨f,he,hf⟩ := represent E Z Z subset_rfl U s
    refine TopCat.PrelocalPredicate.sheafifyOf (P := weakPredicate E Z S) (U := U)
      (f := fun x hs => s.val x ⟨h hs.down⟩) ?_
    exact ⟨f,fun x => restrict_regular h x.val.property (hf x),
      fun x hs => (he x ⟨h hs.down⟩).symm⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def object (U : Opens Z) : ModuleCat ((𝒪).obj.obj (op U)) :=
  letI : Module (WeakSection E Z Z U) (WeakSection E Z S U) :=
    Module.compHom _ (act E Z S h U)
  ModuleCat.of (WeakSection E Z Z U) (WeakSection E Z S U)

def presheaf : PresheafOfModules (𝒪).obj where
  obj U := object E Z S h U.unop
  map {U W} i := ModuleCat.ofHom (X := object E Z S h U.unop)
    (Y := (ModuleCat.restrictScalars (((𝒪).obj).map i).hom).obj (object E Z S h W.unop))
    { toFun := weakRes E Z S i.unop
      map_add' := (weakRes E Z S i.unop).map_add
      map_smul' _ _ := rfl }
  map_id _ := by ext s; rfl
  map_comp _ _ := by ext s; rfl

def along : SheafOfModules (𝒪) where
  val := presheaf E Z S h
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat)
      (X := TopCat.of Z) (presheaf E Z S h).presheaf).mpr
    exact (weakTypes E Z S).property

local notation "M" => along E Z S h

theorem underlying_additive :
    (Third.ringSheaf E Z S).obj ⋙ forget₂ RingCat AddCommGrpCat = (M).val.presheaf := rfl

def evalAt {U : Opens Z} (x : U) (z : PLift (x.val.val ∈ S)) :
    (M).val.obj (op U) →+ ℂ where
  toFun s := (show WeakSection E Z S U from s).val x z
  map_zero' := rfl
  map_add' _ _ := rfl

theorem eval_smul {U : Opens Z} (x : U) (z : PLift (x.val.val ∈ S))
    (r : (𝒪).obj.obj (op U)) (s : (M).val.obj (op U)) :
    evalAt E Z S h x z (r • s) = scalarValue E Z x r * evalAt E Z S h x z s := rfl

theorem eval_res {U W : Opens Z} (i : W ⟶ U) (s : (M).val.obj (op U)) (x : W)
    (z : PLift (x.val.val ∈ S)) : evalAt E Z S h x z (res (M) i s) =
      evalAt E Z S h ⟨x.val,i.le x.property⟩ z s := rfl

theorem eval_ext {U : Opens Z} (s t : (M).val.obj (op U))
    (he : ∀ (x : U) (z : PLift (x.val.val ∈ S)), evalAt E Z S h x z s = evalAt E Z S h x z t) :
    s = t := by
  change (show WeakSection E Z S U from s) = (show WeakSection E Z S U from t)
  exact Subtype.ext (funext fun x => funext fun z => he x z)

theorem along_rep (U : Opens Z) (s : (M).val.obj (op U)) :
    ∃ f : X → ℂ, (∀ (x : U) (z : PLift (x.val.val ∈ S)), evalAt E Z S h x z s = f x.val) ∧
      ∀ x : U, WeakNear E S x.val.val f :=
  represent E Z S h U s

end Oka.Intrinsic
