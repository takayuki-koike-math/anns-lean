module

public import Oka.OnFibres
public import Oka.IntrinsicThird

/-! The morphism of ringed spaces and its actual mathlib direct image of modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.FiniteMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {π : V → B} {Z : Set V} {D : Opens B}
open Transfer Second AnalyticSheaf SiteSections Intrinsic
namespace FiniteOn
variable (h : FiniteOn π Z D)
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]
local notation "𝒪" => structureSheaf (E := B) D
local notation "R" => structureOn V Z

def pullScalar (U : Opens D) :
    Section (E := B) D univ U →+* Third.WeakSection V Z Z (pre h.map U) where
  toFun s := ⟨fun z _ => sectionValue (D := D) (U := U) ⟨h.map z.val,z.property⟩ s,by
    refine TopCat.PrelocalPredicate.sheafifyOf (P := Third.weakPredicate V Z Z) (U := pre h.map U)
      (f := fun z _ => sectionValue (D := D) (U := U) ⟨h.map z.val,z.property⟩ s) ?_
    refine ⟨functionOfSection D U s ∘ π,?_,?_⟩
    · intro z
      let y : U := ⟨h.map z.val,z.property⟩
      have ha := functionOfSection_analytic D U s _ ⟨y.val,y.property,rfl⟩
      obtain ⟨g,hg,he⟩ := h.hol _ z.val.property
      apply (regular_iff z.val.property).mpr
      refine ⟨functionOfSection D U s ∘ g,holNear_analytic.mpr
        (ha.comp_of_eq hg (he.self_of_nhds z.val.property)),?_⟩
      filter_upwards [he] with x hx hs using congrArg (functionOfSection D U s) (hx hs)
    · intro z _
      exact functionOfSection_value D U s ⟨h.map z.val,z.property⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def ringMap : (𝒪) ⟶ ((Opens.map h.map).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology D) (Opens.grothendieckTopology Z)).obj (R) where
  hom := {
    app := fun U => RingCat.ofHom (h.pullScalar U.unop)
    naturality := by intro U W i; ext; rfl }

abbrev directImage (M : SheafOfModules (R)) := push h.ringMap M

abbrev directRing := h.directImage (SheafOfModules.unit (R))

def above {U : Opens D} (x : U) (z : Points π Z x.val.val) : pre h.map U :=
  ⟨⟨z,z.property.1⟩,by
    change h.map ⟨z,z.property.1⟩ ∈ U
    rw [show h.map ⟨z,z.property.1⟩ = x.val from Subtype.ext z.property.2]
    exact x.property⟩

local notation "M" => h.directRing

def value {U : Opens D} (x : U) (z : Points π Z x.val.val) : Sec (M) U →+ ℂ where
  toFun s := scalarValue V Z (h.above x z) s
  map_zero' := rfl
  map_add' _ _ := rfl

theorem value_smul {U : Opens D} (x : U) (z : Points π Z x.val.val)
    (r : Coeff (𝒪) U) (s : Sec (M) U) :
    h.value x z (r • s) = sectionValue x r * h.value x z s := by
  let y : U := ⟨h.map (h.above x z).val,(h.above x z).property⟩
  have he : y = x := Subtype.ext (Subtype.ext z.property.2)
  change sectionValue y r * h.value x z s = _
  rw [he]

theorem value_res {U W : Opens D} (i : W ⟶ U) (s : Sec (M) U) (x : W)
    (z : Points π Z x.val.val) : h.value x z (res (M) i s) =
      h.value ⟨x.val,i.le x.property⟩ z s := rfl

theorem value_ext {U : Opens D} (s t : Sec (M) U)
    (he : ∀ (x : U) (z : Points π Z x.val.val), h.value x z s = h.value x z t) : s = t := by
  apply scalar_ext V Z (U := pre h.map U)
  intro z
  exact he ⟨h.map z.val,z.property⟩ ⟨z.val,z.val.property,rfl⟩

end FiniteOn

end Oka.FiniteMap
