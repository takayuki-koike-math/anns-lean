module

public import Oka.FibreLevelsDense

/-! Iteration of the failure of relative local constancy gives closed analytic levels and dense locally closed layers. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreLevels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan DimensionVector
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {h : Y → ℕ → ℕ} {p : Y} {m : ℕ} {v w : ℕ → ℕ}
variable {E : Set Y} (j : ∀ i k : ℕ, AnalyticSubset B {y | k ≤ h y i})
variable (e : ∀ y, ∃ m, Ends (h y) m) (t : ∀ y, ∀ᶠ z in 𝓝 y, h z ≤ h y)

def level (h : Y → ℕ → ℕ) (E : Set Y) : ℕ → Set Y
  | 0 => E
  | n+1 => varying h (level h E n)

def layer (h : Y → ℕ → ℕ) (E : Set Y) (n : ℕ) : Set Y :=
  level h E n \ level h E (n+1)

theorem decreasing (h : Y → ℕ → ℕ) (E : Set Y) : Antitone (level h E) :=
  antitone_nat_of_succ_le fun _ _ hp => hp.1

theorem disjoint_layers {m n : ℕ} (l : m < n) :
    Disjoint (layer h E m) (layer h E n) :=
  disjoint_left.mpr fun _ i k => i.2 (decreasing h E l k.1)

theorem constant_on_level {n : ℕ} (hp : p ∈ layer h E n) :
    ∀ᶠ y in 𝓝 p, y ∈ level h E n → h y = h p :=
  by_contra fun a => hp.2 ⟨hp.1,a⟩

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] (b : Atlas B)
variable (a : AnalyticSubset B E)
include j e t b a

theorem analytic_level (n : ℕ) : AnalyticSubset B (level h E n) := by
  induction n with
  | zero => exact a
  | succ n ih => exact analytic_varying j e t b ih

theorem layer_dense (n : ℕ) : closure (layer h E n) = level h E n :=
  dense e t (analytic_level j e t b a n).closed

theorem layer_locally_closed (n : ℕ) : IsLocallyClosed (layer h E n) :=
  ⟨_,_,(analytic_level j e t b a (n+1)).closed.isOpen_compl,
    (analytic_level j e t b a n).closed,by ext; exact and_comm⟩
end Oka.Grauert.FibreLevels
