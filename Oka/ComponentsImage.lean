module

public import Oka.ComponentsUnion

/-! The images of the components form a locally finite analytic cover with repetitions, even when the map is proper only on the subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z E K L : Set X} {P Q W : Set Y} {p : Y} {I : Type}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (g : Map A B f) (a : Atlas A) (b : Atlas B)
variable (h : AnalyticSubset A E) (hf : IsProperMap (fun x : E => f x.val))

def views (f : TopCat.of X ⟶ TopCat.of Y) (A : Functions X) (E : Set X)
    (Z : components A E) := f '' Z.val

include a h

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem all : (⋃ Z, views f A E Z) = f '' E := by
  ext y
  rw [mem_iUnion]
  constructor
  · rintro ⟨Z,x,hx,rfl⟩
    exact ⟨x,Z.property.1.2.2 hx,rfl⟩
  rintro ⟨x,hx,rfl⟩
  rw [← cover a h] at hx
  obtain ⟨Z,hZ,hx⟩ := mem_sUnion.mp hx
  exact ⟨⟨Z,hZ⟩,x,hx,rfl⟩

include hf

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem over_compact (k : IsCompact P) :
    {Z : components A E | (views f A E Z ∩ P).Nonempty}.Finite := by
  refine ((locally_finite a h).finite_nonempty_inter_compact (precompact h hf k)).subset ?_
  rintro Z ⟨_,⟨x,hx,rfl⟩,t⟩
  exact ⟨x,hx,Z.property.1.2.2 hx,t⟩

omit [T2Space Y] [SecondCountableTopology Y] in
theorem locally_finite_image : LocallyFinite (views f A E) := by
  intro p
  obtain ⟨K,k,u⟩ := exists_compact_mem_nhds p
  exact ⟨K,u,over_compact a h hf k⟩

include g b
theorem analytic (Z : components A E) : AnalyticSubset B (views f A E Z) :=
  (image_part g a b h hf Z.property.1).1

theorem contained (t : P ∈ parts B (f '' E)) :
    ∃ Z, P ⊆ views f A E Z :=
  member _ (locally_finite_image a h hf) (analytic g a b h hf) b t.1 t.2.1
    (by rw [all a h]; exact t.2.2)
end Oka.Grauert.Components
