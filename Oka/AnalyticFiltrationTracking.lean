module

public import Oka.AnalyticFiltrationIncidence

/-! Constructing each layer while controlling constructible invariants of every earlier level. -/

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

theorem General.track (s : General X R) {D : Set X → X → β}
    (t : ∀ E, AnalyticSubset X.A E → Stratified X (D E)) :
    ∃ (P : AnalyticFiltration X) (A : ∀ n, Stratum X (P.level n) (P.layer n)),
      (∀ n, ∀ z ∈ (A n).domain, R (A n).ambient (A n).inclusion z) ∧
      ∀ m n, m ≤ n → ∀ x ∈ P.layer n, ∀ᶠ y in 𝓝 x,
        y ∈ P.level n → D (P.level m) y = D (P.level m) x := by
  let C := {E : Set X // AnalyticSubset X.A E}
  let S := C × Finset C
  let seen : S → Finset C := fun b => insert b.1 b.2
  have w (b : S) : ∃ F : C, F.val ⊆ b.1.val ∧ closure (b.1.val \ F.val) = b.1.val ∧
      ∃ B : Stratum X b.1.val (b.1.val \ F.val),
        (∀ z ∈ B.domain, R B.ambient B.inclusion z) ∧
        ∀ E ∈ seen b, ∀ x ∈ b.1.val \ F.val, ∀ᶠ y in 𝓝 x,
          y ∈ b.1.val → D E.val y = D E.val x := by
    have g := General.finite (X := X)
      (G := fun E : C => fun _ i z => ∀ᶠ y in 𝓝 z, D E.val (i.base y) = D E.val (i.base z))
      (seen b).finite_toSet (fun E _ => general_constant (t E.val E.property))
    obtain ⟨F,a,l,k,B,j⟩ := (s.and g).step b.1.property
    exact ⟨⟨F,a⟩,l,k,B,fun z h => (j z h).1,fun E e =>
      B.locally (H := D E.val) (fun z h => (j z h).2 E e)⟩
  choose step l k B r q using w
  let b : ℕ → S := Nat.rec (⟨univ,analytic_univ X.A⟩,∅)
    (fun _ c => (step c,seen c))
  let P : AnalyticFiltration X :=
    { level := fun n => (b n).1.val
      first := rfl
      analytic := fun n => (b n).1.property
      nested := fun n => l (b n)
      full := fun n => k (b n) }
  have past (m n : ℕ) (u : m ≤ n) : (b m).1 ∈ seen (b n) := by
    induction u with
    | refl => exact Finset.mem_insert_self _ _
    | step _ ih => exact Finset.mem_insert_of_mem ih
  exact ⟨P,fun n => B (b n),fun n => r (b n),
    fun m n u => q (b n) _ (past m n u)⟩
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
