module

public import Oka.AnalyticFiltrationPartition

/-! Iterating an operation that removes a relative dense open from each closed analytic subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.AnalyticFiltration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}
variable {x : X} {m : ℕ}

theorem of_step (R : Set X → Set X → Prop)
    (h : ∀ E : Set X, AnalyticSubset X.A E →
      ∃ F, AnalyticSubset X.A F ∧ F ⊆ E ∧ closure (E \ F) = E ∧ R E (E \ F)) :
    ∃ P : AnalyticFiltration X, ∀ n, R (P.level n) (P.layer n) := by
  let C := {E : Set X // AnalyticSubset X.A E}
  have w (E : C) : ∃ F : C, F.val ⊆ E.val ∧ closure (E.val \ F.val) = E.val ∧
      R E.val (E.val \ F.val) := by
    obtain ⟨F,a,t,k,r⟩ := h _ E.property
    exact ⟨⟨F,a⟩,t,k,r⟩
  choose step j d r using w
  let A : ℕ → C := Nat.rec ⟨univ,analytic_univ X.A⟩ (fun _ E => step E)
  let P : AnalyticFiltration X :=
    { level := fun n => (A n).val
      first := rfl
      analytic := fun n => (A n).property
      nested := fun n => j (A n)
      full := fun n => d (A n) }
  exact ⟨P,fun n => r (A n)⟩

def Adapted (P : AnalyticFiltration X) (H : X → α) : Prop :=
  ∀ n, ∀ x ∈ P.layer n, ∀ᶠ z in 𝓝 x, z ∈ P.level n → H z = H x

theorem of_stratified (s : Constructible.Stratified X H) :
    ∃ P : AnalyticFiltration X, P.Adapted H :=
  of_step (fun E L => ∀ x ∈ L, ∀ᶠ z in 𝓝 x, z ∈ E → H z = H x) (fun _ a => s.open_piece a)

theorem Adapted.locally_constant {P : AnalyticFiltration X} (t : P.Adapted H) (n : ℕ) :
    IsLocallyConstant (fun x : P.layer n => H x.val) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [continuous_subtypeVal.continuousAt.eventually (t n x.val x.property)] with z hz
  exact hz z.property.1
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
