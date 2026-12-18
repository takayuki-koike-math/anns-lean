module

public import Oka.AnalyticFiltrationRegular
public import Oka.AnalyticSetsFamilies

/-! Membership in a locally finite family of analytic sets is a single constructible invariant. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.AnalyticFiltration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 245000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Constructible
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}
variable {x : X} {m : ℕ}
variable {R P : (Z : AnalyticSpace) → (Z ⟶ X) → Z → Prop}

theorem incidence {D : Set (Set X)} (t : Local D) (a : ∀ F ∈ D, AnalyticSubset X.A F) :
    Stratified X (fun x => {F ∈ D | x ∈ F}) := by
  apply Constructible.stratified_iff.mpr
  intro E k r
  let B := {F ∈ D | ¬ E ⊆ F}
  have l : Local B := t.mono (fun _ b => b.1)
  have c : ∀ F ∈ B, AnalyticSubset X.A F := fun F b => a F b.1
  have u : ¬ E ⊆ ⋃₀ B := by
    intro h
    obtain ⟨F,b,j⟩ := r.member X.atlas k l c h
    exact b.2 j
  refine ⟨{F ∈ D | E ⊆ F},E ∩ ⋃₀ B,AnalyticSets.inter k (l.analytic c),
    ⟨inter_subset_left,fun h => u (h.trans inter_subset_right)⟩,?_⟩
  intro x w
  ext F
  refine ⟨fun b => ⟨b.1,?_⟩,fun b => ⟨b.1,b.2 w.1⟩⟩
  by_contra e
  exact w.2 ⟨w.1,F,⟨b.1,e⟩,b.2⟩

def through (X : AnalyticSpace) (E : Set X) (x : X) := {F ∈ components X.A E | x ∈ F}

theorem through_stratified (a : AnalyticSubset X.A E) : Stratified X (through X E) :=
  incidence (locally_finite X.atlas a) (fun _ t => t.1.1)

def Compatible (P : AnalyticFiltration X) : Prop :=
  ∀ m n, m ≤ n → ∀ E ∈ components X.A (P.level m), ∀ x ∈ P.layer n,
    x ∈ E → ∀ᶠ y in 𝓝 x, y ∈ P.level n → y ∈ E
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
