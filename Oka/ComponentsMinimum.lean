module

public import Oka.ComponentsThresholds

/-! The generic ranks are the actual separate minima in all degrees, attained simultaneously on a dense relatively open subset. The exceptional set is analytic. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable {T : Type} {Z L : Set Y}
variable {K F : Set Y} {P Q : Set Y}
variable (v : ℕ → Y → ℕ)

def least (P : Set Y) (q : ℕ) := sInf (v q '' P)

omit [TopologicalSpace Y] in
theorem least_le (hp : p ∈ P) (q : ℕ) : least v P q ≤ v q p :=
  Nat.sInf_le (mem_image_of_mem _ hp)

omit [TopologicalSpace Y] in
theorem minimum (hp : p ∈ P) :
    p ∉ jumps (threshold v) P ↔ ∀ q, v q p = least v P q := by
  rw [outside _ _ hp]
  constructor
  · intro h q
    apply le_antisymm _ (least_le v hp q)
    by_contra! n
    have i : P ⊆ threshold v (q,least v P q) := (h _).mp n
    obtain ⟨y,k,e⟩ := Nat.sInf_mem (show (v q '' P).Nonempty from
      (nonempty_of_mem hp).image _)
    change v q y = least v P q at e
    exact Nat.not_succ_le_self _ ((i k : least v P q + 1 ≤ v q y).trans e.le)
  intro h i
  refine ⟨fun e y hy => ?_,fun k => k hp⟩
  exact le_trans (show i.2+1 ≤ v i.1 p from e) ((h _).le.trans (least_le v hy _))

variable (h : RankConditions B v)
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B)
include b h

theorem generic (a : AnalyticSubset B P) (r : Irreducible B P) :
    ∃ Z, AnalyticSubset B Z ∧ Z ⊆ P ∧ closure (P \ Z) = P ∧
      ∀ p ∈ P, p ∉ Z ↔ ∀ q, v q p = least v P q := by
  let J := jumps (threshold v) P
  have l := locally_finite_thresholds v h
  refine ⟨P ∩ J,AnalyticSets.inter a (jumps_analytic _ _ l h.analytic),
    inter_subset_left,?_,?_⟩
  · rw [show P \ (P ∩ J) = P \ J by ext y; simp]
    exact dense _ _ l h.analytic b a r
  intro p hp
  rw [← minimum v hp]
  simp only [Set.mem_inter_iff,hp,true_and,J]
end Oka.Grauert.Components
