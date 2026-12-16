module

public import Oka.DirectImage

/-! Sections on inverse images as functions locally extendible at every point of the source. -/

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
local notation "M" => h.directRing

def ofFunction (U : Opens D) (f : V → ℂ) (hf : ∀ x : U, ∀ z ∈ Points π Z x.val.val, Regular Z f z) :
    Sec (M) U :=
  makeSection V Z Z (pre h.map U) f (fun z => by
    obtain ⟨g,hg,he⟩ := hf ⟨h.map z.val,z.property⟩ z.val ⟨z.val.property,rfl⟩
    exact (regular_iff z.val.property).mpr ⟨g,holNear_analytic.mpr hg,he⟩)

theorem exists_function (U : Opens D) (s : Sec (M) U) :
    ∃ f : V → ℂ, (∀ (x : U) (z : Points π Z x.val.val), h.value x z s = f z) ∧
      ∀ x : U, ∀ z ∈ Points π Z x.val.val, Regular Z f z := by
  obtain ⟨f,he,hf⟩ := represent V Z Z subset_rfl (pre h.map U) s
  refine ⟨f,fun x z => he (h.above x z) ⟨z.property.1⟩,?_⟩
  intro x z hz
  obtain ⟨g,hg,hge⟩ := (regular_iff hz.1).mp (hf (h.above x ⟨z,hz⟩))
  exact ⟨g,holNear_analytic.mp hg,hge⟩

end FiniteOn

end Oka.FiniteMap
