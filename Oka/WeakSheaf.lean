module

public import Oka.WeakCharts
public import Oka.OpenGeneration

/-! The sheaf of functions on S that are locally extendible on S and locally bounded on D. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]
variable (E)
open AnalyticSheaf SiteSections
variable (D : Set X) (S : Set X)

abbrev Values (x : D) := PLift (x.val ∈ S) → ℂ

def weakPredicate : TopCat.PrelocalPredicate (X := TopCat.of D) (Values D S) where
  pred {U} s := ∃ f : X → ℂ, (∀ x : U, WeakNear E S x.val.val f) ∧
    ∀ (x : U) (z : PLift (x.val.val ∈ S)), f x.val = s x z
  res i _ hs := by
    obtain ⟨f,hf,he⟩ := hs
    exact ⟨f,fun x => hf ⟨x.val,i.le x.property⟩,fun x => he ⟨x.val,i.le x.property⟩⟩

def weakTypes : TopCat.Sheaf (Type _) (TopCat.of D) :=
  TopCat.subsheafToTypes (weakPredicate E D S).sheafify

variable {E D S}

theorem weak_add {U : Opens D} {a b : ∀ p : U, Values D S p.val}
    (ha : (weakPredicate E D S).sheafify.pred a) (hb : (weakPredicate E D S).sheafify.pred b) :
    (weakPredicate E D S).sheafify.pred (a+b) := by
  apply (weakPredicate E D S).sheafify_inductionOn₂' (weakPredicate E D S)
    (weakPredicate E D S) (fun a b => a+b) ?_ ha hb
  rintro U W a b ⟨f,hf,he⟩ ⟨g,hg,he'⟩
  exact ⟨f+g,fun x => (hf ⟨x.val,x.property.1⟩).add (hg ⟨x.val,x.property.2⟩),
    fun x z => congrArg₂ (·+·) (he ⟨x.val,x.property.1⟩ z) (he' ⟨x.val,x.property.2⟩ z)⟩

theorem weak_mul {U : Opens D} {a b : ∀ p : U, Values D S p.val}
    (ha : (weakPredicate E D S).sheafify.pred a) (hb : (weakPredicate E D S).sheafify.pred b) :
    (weakPredicate E D S).sheafify.pred (a*b) := by
  apply (weakPredicate E D S).sheafify_inductionOn₂' (weakPredicate E D S)
    (weakPredicate E D S) (fun a b => a*b) ?_ ha hb
  rintro U W a b ⟨f,hf,he⟩ ⟨g,hg,he'⟩
  exact ⟨f*g,fun x => (hf ⟨x.val,x.property.1⟩).mul (hg ⟨x.val,x.property.2⟩),
    fun x z => congrArg₂ (·*·) (he ⟨x.val,x.property.1⟩ z) (he' ⟨x.val,x.property.2⟩ z)⟩

theorem weak_neg {U : Opens D} {a : ∀ p : U, Values D S p.val}
    (ha : (weakPredicate E D S).sheafify.pred a) :
    (weakPredicate E D S).sheafify.pred (-a) := by
  apply (weakPredicate E D S).sheafify_inductionOn' (fun a => -a) ?_ ha
  rintro U a ⟨f,hf,he⟩
  exact ⟨-f,fun x => (hf x).neg,fun x z => congrArg Neg.neg (he x z)⟩

variable (E D S)

def weakRing (U : Opens D) : Subring (∀ p : U, Values D S p.val) where
  carrier := {s | (weakPredicate E D S).sheafify.pred (U := U) s}
  zero_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := weakPredicate E D S)
    ⟨fun _ => 0,fun _ => weak_of_hol _ (Eventually.of_forall fun _ => contMDiffAt_const),fun _ _ => rfl⟩
  one_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := weakPredicate E D S)
    ⟨fun _ => 1,fun _ => weak_of_hol _ (Eventually.of_forall fun _ => contMDiffAt_const),fun _ _ => rfl⟩
  add_mem' := weak_add
  mul_mem' := weak_mul
  neg_mem' := weak_neg

abbrev WeakSection (U : Opens D) := ↥(weakRing E D S U)

def weakRes {U W : Opens D} (i : W ⟶ U) :
    WeakSection E D S U →+* WeakSection E D S W where
  toFun s := ⟨fun x => s.val ⟨x.val, i.le x.property⟩,
    (weakPredicate E D S).sheafify.res i s.val s.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def ringPresheaf : (Opens D)ᵒᵖ ⥤ RingCat where
  obj U := RingCat.of (WeakSection E D S U.unop)
  map i := RingCat.ofHom (weakRes E D S i.unop)
  map_id _ := by ext a p h; rfl
  map_comp _ _ := by ext a p h; rfl

def ringSheaf : TopCat.Sheaf RingCat (TopCat.of D) :=
  ⟨ringPresheaf E D S,by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat)
      (X := TopCat.of D) (ringPresheaf E D S)).mpr
    exact (weakTypes E D S).property⟩

def ringValue (U : Opens D) (x : U) (hx : x.val.val ∈ S) :
    (ringSheaf E D S).obj.obj (op U) →+* ℂ where
  toFun s := (show WeakSection E D S U from s).val x ⟨hx⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable (D : Opens X) (S : Set X)

def pullScalar (U : Opens D) :
    Section (E := E) D univ U →+* WeakSection E (D : Set X) S U where
  toFun s := ⟨fun x _ => sectionValue x s, by
    refine TopCat.PrelocalPredicate.sheafifyOf (P := weakPredicate E (D : Set X) S) (U := U)
      (f := fun x _ => sectionValue x s) ?_
    exact ⟨functionOfSection D U s,fun x => weak_of_hol S
      (holNear_section D U s _ ⟨x.val,x.property,rfl⟩),
      fun x _ => functionOfSection_value D U s x⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

local notation "𝒪" => structureSheaf (E := E) D

def weakObject (U : Opens D) : ModuleCat ((𝒪).obj.obj (op U)) :=
  letI : Module (Section (E := E) D univ U) (WeakSection E (D : Set X) S U) :=
    Module.compHom _ (pullScalar E D S U)
  ModuleCat.of (Section (E := E) D univ U) (WeakSection E (D : Set X) S U)

def weakPresheaf : PresheafOfModules (𝒪).obj where
  obj U := weakObject E D S U.unop
  map {U W} i := ModuleCat.ofHom (X := weakObject E D S U.unop)
    (Y := (ModuleCat.restrictScalars (((𝒪).obj).map i).hom).obj (weakObject E D S W.unop))
    { toFun := weakRes E (D : Set X) S i.unop
      map_add' := (weakRes E (D : Set X) S i.unop).map_add
      map_smul' _ _ := rfl }
  map_id _ := by ext s; rfl
  map_comp _ _ := by ext s; rfl

/-- Sections over U are functions on S ∩ U, bounded locally at all points of U. -/
def weakSheaf : SheafOfModules (𝒪) where
  val := weakPresheaf E D S
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat)
      (X := TopCat.of D) (weakPresheaf E D S).presheaf).mpr
    exact (weakTypes E (D : Set X) S).property

local notation "M" => weakSheaf E D S

def value {U : Opens D} (x : U) (z : PLift (x.val.val ∈ S)) :
    (M).val.obj (op U) →+ ℂ where
  toFun s := (show WeakSection E (D : Set X) S U from s).val x z
  map_zero' := rfl
  map_add' _ _ := rfl

theorem value_smul {U : Opens D} (x : U) (z : PLift (x.val.val ∈ S))
    (r : (𝒪).obj.obj (op U)) (s : (M).val.obj (op U)) :
    value E D S x z (r • s) = sectionValue x r * value E D S x z s := rfl

theorem value_res {U W : Opens D} (i : W ⟶ U) (s : (M).val.obj (op U)) (x : W)
    (z : PLift (x.val.val ∈ S)) : value E D S x z (res (M) i s) =
      value E D S ⟨x.val,i.le x.property⟩ z s := rfl

theorem value_ext {U : Opens D} (s t : (M).val.obj (op U))
    (he : ∀ (x : U) (z : PLift (x.val.val ∈ S)), value E D S x z s = value E D S x z t) : s = t := by
  change (show WeakSection E (D : Set X) S U from s) = (show WeakSection E (D : Set X) S U from t)
  exact Subtype.ext (funext fun x => funext fun z => he x z)

def ofFunction (U : Opens D) (f : X → ℂ) (hf : ∀ x : U, WeakNear E S x.val.val f) :
    (M).val.obj (op U) :=
  (show WeakSection E (D : Set X) S U from ⟨fun x _ => f x.val,
    TopCat.PrelocalPredicate.sheafifyOf (P := weakPredicate E (D : Set X) S)
      ⟨f,hf,fun _ _ => rfl⟩⟩)

theorem exists_function (U : Opens D) (s : (M).val.obj (op U)) :
    ∃ f : X → ℂ, (∀ (x : U) (z : PLift (x.val.val ∈ S)), value E D S x z s = f x.val) ∧
      ∀ x : U, WeakNear E S x.val.val f := by
  let R := fun (u : X) (c : ℂ) => ∀ (x : U), x.val.val = u → ∀ hx : PLift (x.val.val ∈ S),
    value E D S x hx s = c
  have ex (u : X) : ∃ c, R u c := by
    by_cases hz : ∃ x : U, x.val.val = u ∧ x.val.val ∈ S
    · obtain ⟨x,rfl,hx⟩ := hz
      refine ⟨value E D S x ⟨hx⟩ s, ?_⟩
      intro y hy h
      have he : y = x := Subtype.ext (Subtype.ext hy)
      subst y
      rfl
    · exact ⟨0,fun x h hx => (hz ⟨x,h,hx.down⟩).elim⟩
  choose f hf using ex
  refine ⟨f, fun x z => hf _ x rfl z, ?_⟩
  intro x
  obtain ⟨W,hW,i,g,hg,he⟩ := (show WeakSection E (D : Set X) S U from s).property x
  apply (hg ⟨x.val,hW⟩).congr
  filter_upwards [(ambientOpen D W).isOpen.mem_nhds ⟨x.val,hW,rfl⟩] with w hw
  obtain ⟨y,hy,rfl⟩ := hw
  intro hs
  exact (he ⟨y,hy⟩ ⟨hs⟩).trans (hf _ ⟨y,i.le hy⟩ rfl ⟨hs⟩)

end Oka.Third
