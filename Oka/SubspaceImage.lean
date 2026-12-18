module

public import Oka.OnFibres
public import Oka.IntrinsicThird

/-! The same finite map with an arbitrary reduced subspace as target, including a singular one. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.FiniteMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {π : V → B} {Z : Set V} {D : Set B}
open Transfer Second AnalyticSheaf SiteSections Intrinsic
namespace FiniteOn
variable (h : FiniteOn π Z D)
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]
local notation "𝒪" => structureOn B D
local notation "R" => structureOn V Z

def pullOn (U : Opens D) :
    Third.WeakSection B D D U →+* Third.WeakSection V Z Z (pre h.map U) where
  toFun s := ⟨fun z _ => scalarValue B D (U := U) ⟨h.map z.val,z.property⟩ s,by
    refine TopCat.PrelocalPredicate.sheafifyOf (P := Third.weakPredicate V Z Z) (U := pre h.map U)
      (f := fun z _ => scalarValue B D (U := U) ⟨h.map z.val,z.property⟩ s) ?_
    obtain ⟨F,he,hF⟩ := represent B D D subset_rfl U s
    refine ⟨F ∘ π,?_,?_⟩
    · intro z
      let y : U := ⟨h.map z.val,z.property⟩
      obtain ⟨u,hu,hue⟩ := (regular_iff y.val.property).mp (hF y)
      obtain ⟨g,hg,hge⟩ := h.hol _ z.val.property
      have hgy : g z.val.val = y.val.val := hge.self_of_nhds z.val.property
      have ht : Tendsto g (𝓝 z.val.val) (𝓝 y.val.val) := by rw [← hgy]; exact hg.continuousAt
      apply (regular_iff z.val.property).mpr
      refine ⟨u ∘ g,holNear_analytic.mpr ((holNear_analytic.mp hu).comp_of_eq hg hgy),?_⟩
      filter_upwards [ht.eventually hue,hge] with w hw hew hwz
      simp only [Function.comp_apply,hew hwz]
      rw [hew hwz] at hw
      exact hw (h.maps hwz)
    · intro z _
      exact (he ⟨h.map z.val,z.property⟩ ⟨h.maps z.val.property⟩).symm⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def subspaceMap : (𝒪) ⟶ ((Opens.map h.map).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology D) (Opens.grothendieckTopology Z)).obj (R) where
  hom := {
    app := fun U => RingCat.ofHom (h.pullOn U.unop)
    naturality := by intro U W i; ext; rfl }

abbrev subspaceImage (M : SheafOfModules (R)) := push h.subspaceMap M

abbrev subspaceRing := h.subspaceImage (SheafOfModules.unit (R))

def aboveSub {U : Opens D} (x : U) (z : Points π Z x.val.val) : pre h.map U :=
  ⟨⟨z,z.property.1⟩,by
    change h.map ⟨z,z.property.1⟩ ∈ U
    rw [show h.map ⟨z,z.property.1⟩ = x.val from Subtype.ext z.property.2]
    exact x.property⟩

local notation "M" => h.subspaceRing

def evalSub {U : Opens D} (x : U) (z : Points π Z x.val.val) : Sec (M) U →+ ℂ where
  toFun s := scalarValue V Z (h.aboveSub x z) s
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evalSub_smul {U : Opens D} (x : U) (z : Points π Z x.val.val)
    (r : Coeff (𝒪) U) (s : Sec (M) U) :
    h.evalSub x z (r • s) = scalarValue B D x r * h.evalSub x z s := by
  let y : U := ⟨h.map (h.aboveSub x z).val,(h.aboveSub x z).property⟩
  have he : y = x := Subtype.ext (Subtype.ext z.property.2)
  change scalarValue B D y r * h.evalSub x z s = _
  rw [he]

theorem evalSub_res {U W : Opens D} (i : W ⟶ U) (s : Sec (M) U) (x : W)
    (z : Points π Z x.val.val) : h.evalSub x z (res (M) i s) =
      h.evalSub ⟨x.val,i.le x.property⟩ z s := rfl

theorem evalSub_ext {U : Opens D} (s t : Sec (M) U)
    (he : ∀ (x : U) (z : Points π Z x.val.val), h.evalSub x z s = h.evalSub x z t) : s = t := by
  apply scalar_ext V Z (U := pre h.map U)
  intro z
  exact he ⟨h.map z.val,z.property⟩ ⟨z.val,z.val.property,rfl⟩

def ofSubFunction (U : Opens D) (f : V → ℂ) (hf : ∀ x : U, ∀ z ∈ Points π Z x.val.val, Regular Z f z) :
    Sec (M) U :=
  makeSection V Z Z (pre h.map U) f (fun z => by
    obtain ⟨g,hg,he⟩ := hf ⟨h.map z.val,z.property⟩ z.val ⟨z.val.property,rfl⟩
    exact (regular_iff z.val.property).mpr ⟨g,holNear_analytic.mpr hg,he⟩)

theorem sub_function (U : Opens D) (s : Sec (M) U) :
    ∃ f : V → ℂ, (∀ (x : U) (z : Points π Z x.val.val), h.evalSub x z s = f z) ∧
      ∀ x : U, ∀ z ∈ Points π Z x.val.val, Regular Z f z := by
  obtain ⟨f,he,hf⟩ := represent V Z Z subset_rfl (pre h.map U) s
  refine ⟨f,fun x z => he (h.aboveSub x z) ⟨z.property.1⟩,?_⟩
  intro x z hz
  obtain ⟨g,hg,hge⟩ := (regular_iff hz.1).mp (hf (h.aboveSub x ⟨z,hz⟩))
  exact ⟨g,holNear_analytic.mp hg,hge⟩

end FiniteOn

end Oka.FiniteMap
