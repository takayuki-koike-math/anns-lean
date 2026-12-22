module

public import ANNS.ChapterIII.BumpPassage

/-! # ANNS III.2.181. Crossing an arbitrary compact interval of critical values -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}
variable {V Q : Opens X} {w : X → ℝ} {ι : Type} {P : ι → Site A}
open ComplexGeometry.AnalyticGeometry 
open ComplexGeometry.AnalyticGeometry.Contraction (sublevel)
open ComplexGeometry.AnalyticGeometry.Exhaustion (Exhausts closed_levels)
variable {a b c t : ℝ}

theorem Band.pass [T2Space X] [Finite ι] (l : Coordinates A) (h : Band P v a b)
    (d : Continuous v) (e : Exhausts v) (i : a ≤ b) :
    Passage A (sublevel d a) (sublevel d b) := by
  obtain ⟨u,r,ε,z,k⟩ := h.advance l d e
  have step (x y : ℝ) (m : a ≤ x) (n : x ≤ y) (o : y ≤ b) (p : y ≤ x + ε) :
      Passage A (sublevel d x) (sublevel d y) := by
    refine (r.pass l h d e (c := x) ⟨m,n.trans o⟩).shrink
      (fun _ j => lt_of_lt_of_le j n) ?_
    intro t ht
    change v t < y at ht
    change u t < x
    rcases lt_or_ge (v t) x with j|j
    · exact lt_of_le_of_lt ((r.data l h d e).2.2.2 t) j
    exact lt_of_add_lt_add_right ((k t ⟨m.trans j,ht.le.trans o⟩).trans_lt (ht.trans_le p))
  have aux (n : ℕ) (c : ℝ) (m : a ≤ c) (o : c ≤ b) (p : c ≤ a + n * ε) :
      Passage A (sublevel d a) (sublevel d c) := by
    induction n generalizing c with
    | zero =>
      have j : c = a := le_antisymm (by simpa using p) m
      subst c
      exact .refl _
    | succ n ih =>
      rcases le_total c (a + n * ε) with t|t
      · exact ih c m o t
      have f : a ≤ a + n * ε := le_add_of_nonneg_right (by positivity)
      refine (ih _ f (t.trans o) le_rfl).trans (step _ _ f t o ?_)
      push_cast at p
      linarith
  obtain ⟨n,w⟩ := exists_nat_gt ((b-a)/ε)
  exact aux n b i le_rfl (by linarith [(div_lt_iff₀ z).mp w])

/-- Passage from one critical level to another with no regularity
    assumption on the two level sets or the intervening ones. -/
theorem passage [T2Space X] (l : Coordinates A) (d : Continuous v) (e : Exhausts v)
    (s : CkStrictOn A 2 v (v ⁻¹' Icc a b)) (i : a ≤ b) :
    Passage A (sublevel d a) (sublevel d b) := by
  obtain ⟨_,_,_,h⟩ := Band.choose l d e s
  exact h.pass l d e i

end ANNS.ChapterIII.Bumping.Support
