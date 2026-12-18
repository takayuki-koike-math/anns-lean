module

public import Oka.AnalyticSetsUnions

/-! Noetherian induction for global analytic subsets whose traces decrease strictly on a fixed compact set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable {T : Type} {Z L : Set Y}
variable {K F : Set Y} {G P : Set (Set Y)}
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B)

def Smaller (B : Functions Y) (K Z E : Set Y) : Prop :=
  AnalyticSubset B Z ∧ Z ⊆ E ∧ ¬ E ∩ K ⊆ Z

include b
theorem wellFounded (k : IsCompact K) : WellFounded (Smaller B K) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,h⟩
  let T (n : ℕ) := f (n+1)
  have a (n) : AnalyticSubset B (T n) := (h n).1
  have m : Antitone T := antitone_nat_of_succ_le fun n => (h (n+1)).2.1
  obtain ⟨n,V,t,e⟩ := descending b T a m k
  apply (h (n+1)).2.2
  rintro x ⟨hx,hK⟩
  exact (e (n+1) (Nat.le_succ n) x (t hK)).mpr ((e n le_rfl x (t hK)).mp hx)

theorem induction (k : IsCompact K) (Q : Set Y → Prop)
    (step : ∀ E, AnalyticSubset B E → (∀ Z, Smaller B K Z E → Q Z) → Q E)
    (a : AnalyticSubset B E) : Q E := by
  apply (wellFounded b k).induction (C := fun Z => AnalyticSubset B Z → Q Z) E _ a
  exact fun Z ih u => step Z u (fun T e => ih T e e.1)
end Oka.Grauert.AnalyticSets
