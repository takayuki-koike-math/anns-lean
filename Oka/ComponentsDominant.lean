module

public import Oka.ComponentsImage

/-! The maximal component images are precisely the irreducible components of the image. Each is attained by finitely many source components. -/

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

def over (f : TopCat.of X ⟶ TopCat.of Y) (A : Functions X) (E : Set X) (P : Set Y) :=
  {Z : components A E | views f A E Z = P}

include g a b h hf

theorem image_iff :
    P ∈ components B (f '' E) ↔ (over f A E P).Nonempty ∧
      ∀ Z : components A E, P ⊆ views f A E Z → views f A E Z = P := by
  constructor
  · intro t
    have m (Z : components A E) (i : P ⊆ views f A E Z) : views f A E Z = P :=
      Subset.antisymm (t.2 (image_part g a b h hf Z.property.1) i) i
    obtain ⟨Z,k⟩ := contained g a b h hf t.1
    exact ⟨⟨Z,m Z k⟩,m⟩
  rintro ⟨⟨Z,e⟩,m⟩
  have w : views f A E Z = P := e
  refine ⟨w ▸ image_part g a b h hf Z.property.1,?_⟩
  intro Q q i
  obtain ⟨W,k⟩ := contained g a b h hf q
  exact k.trans (m W (le_trans i k)).le

variable (t : P ∈ components B (f '' E))
include t

omit g b [T2Space Y] [SecondCountableTopology Y] in
theorem over_finite : (over f A E P).Finite := by
  obtain ⟨y,hy⟩ := t.1.2.1.1
  apply ((locally_finite_image a h hf).point_finite y).subset
  intro Z hz
  change y ∈ views f A E Z
  exact (show views f A E Z = P from hz).symm ▸ hy

theorem attained : (over f A E P).Nonempty ∧ (over f A E P).Finite :=
  ⟨((image_iff g a b h hf).mp t).1,over_finite a h hf t⟩
end Oka.Grauert.Components
