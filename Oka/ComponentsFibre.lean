module

public import Oka.ComponentsIncidence

/-! A general fibre over an image component meets precisely the finitely many source components mapping onto it. This counts components of the source, not components of the fibre. -/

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

variable (t : P ∈ components B (f '' E))
include g a b h hf t

theorem incidence (y : Y) (hy : y ∈ P) :
    y ∉ jumps (views f A E) P ↔ ∀ Z : components A E,
      (∃ x ∈ Z.val, f x = y) ↔ Z ∈ over f A E P := by
  rw [outside _ _ hy]
  have k := ((image_iff g a b h hf).mp t).2
  exact forall_congr' fun Z => iff_congr Iff.rfl
    ⟨k Z,fun hz => (show views f A E Z = P from hz).ge⟩

theorem generic_fibre :
    ∃ W : Set Y, AnalyticSubset B W ∧ W ⊆ P ∧ closure (P \ W) = P ∧
      (over f A E P).Nonempty ∧ (over f A E P).Finite ∧
      ∀ y ∈ P \ W, ∀ Z : components A E,
        (∃ x ∈ Z.val, f x = y) ↔ Z ∈ over f A E P := by
  let J := jumps (views f A E) P
  have l := locally_finite_image a h hf
  have v := analytic g a b h hf
  obtain ⟨m,n⟩ := attained g a b h hf t
  refine ⟨P ∩ J,AnalyticSets.inter t.1.1 (jumps_analytic _ _ l v),
    inter_subset_left,?_,m,n,fun y hy => (incidence g a b h hf t y hy.1).mp
      (fun k => hy.2 ⟨hy.1,k⟩)⟩
  have e : P \ (P ∩ J) = P \ J := by ext x; simp
  rw [e]
  exact dense _ _ l v b t.1.1 t.1.2.1
end Oka.Grauert.Components
