module

public import ANNS.ChapterIII.EmbeddedAdvance
public import ANNS.ChapterIII.SingularRungeLimits
public import ANNS.ChapterIII.BumpConvexity

/-! # ANNS III.2.157. Runge approximation up to arbitrary levels on singular spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1960000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support.Embedded

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}

open ComplexGeometry.AnalyticGeometry.Contraction (sublevel)
open ComplexGeometry.AnalyticGeometry.Exhaustion (Exhausts closed_levels)
variable {s : Ball A} {c d t ε : ℝ} {w u : X → ℝ}
variable {I : Type} {P : I → Ball A} {V : Opens X}
open ANNS.ChapterIII.Bumping.Runge
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)
include a

theorem add (z : Controlled A V) (e : V = U ⊔ (V ⊓ s.dom))
    (r : Approximates A (U ⊓ s.dom) s.dom) : Approximates A U V := by
  have i : U ≤ V := le_sup_left.trans_eq e.symm
  have j : Approximates A (U ⊓ (V ⊓ s.dom)) (V ⊓ s.dom) := by
    rw [← inf_assoc,inf_eq_left.mpr i]
    exact r.shrink (inf_le_inf i le_rfl) inf_le_right
  have k : Controlled A (U ⊔ (V ⊓ s.dom)) := by rw [← e]; exact z
  exact e.symm ▸ Singular.approximates_union a k j

theorem Steps.approximate [Finite I] (r : Steps P c d v w) (h : Valid P c d v)
    (i : t ∈ Icc c d) :
    Approximates A (sublevel h.cont t) (sublevel (r.valid h).cont t) := by
  induction r with
  | start => exact .refl _ _
  | step r j k q ih =>
    have b := r.valid h
    exact ih.trans (add a (q.controlled i) (lower_cover k b.cont q.cont t)
      ((b.good j).runge a b.cont t))

theorem Valid.approximate [Finite I] (h : Valid P c d v) (i : c ≤ d) :
    Approximates A (sublevel h.cont c) (sublevel h.cont d) := by
  obtain ⟨u,r,ε,z,k⟩ := h.advance
  have step (x y : ℝ) (m : c ≤ x) (n : x ≤ y) (o : y ≤ d) (p : y ≤ x + ε) :
      Approximates A (sublevel h.cont x) (sublevel h.cont y) := by
    refine (r.approximate a h (t := x) ⟨m,n.trans o⟩).shrink
      (fun _ j => lt_of_lt_of_le j n) ?_
    intro t ht
    change v t < y at ht
    change u t < x
    rcases lt_or_ge (v t) x with j|j
    · exact lt_of_le_of_lt (r.le t) j
    exact lt_of_add_lt_add_right ((k t ⟨m.trans j,ht.le.trans o⟩).trans_lt (ht.trans_le p))
  have aux (n : ℕ) (b : ℝ) (m : c ≤ b) (o : b ≤ d) (p : b ≤ c + n * ε) :
      Approximates A (sublevel h.cont c) (sublevel h.cont b) := by
    induction n generalizing b with
    | zero =>
      have j : b = c := le_antisymm (by simpa using p) m
      subst b
      exact .refl _ _
    | succ n ih =>
      rcases le_total b (c + n * ε) with t|t
      · exact ih b m o t
      have f : c ≤ c + n * ε := le_add_of_nonneg_right (by positivity)
      refine (ih _ f (t.trans o) le_rfl).trans (step _ _ f t o ?_)
      push_cast at p
      linarith
  obtain ⟨n,w⟩ := exists_nat_gt ((d-c)/ε)
  exact aux n d i le_rfl (by linarith [(div_lt_iff₀ z).mp w])

theorem interval (k : Continuous v) (e : Exhausts v)
    (s : CkStrictOn A 2 v (v ⁻¹' Icc c d)) (i : c ≤ d) :
    Approximates A (sublevel k c) (sublevel k d) := by
  obtain ⟨_,_,_,h⟩ := choose_band k e s
  exact h.approximate a i

theorem approximate (k : Continuous v) (e : Exhausts v)
    (s : ∀ x, c ≤ v x → CkStrictAt A 2 v x) :
    Approximates A (sublevel k c) ⊤ :=
  Singular.all_levels a k e fun _ i _ j => interval a k e (fun x q => s x (i.trans q.1)) j

/-- The Levi problem for a reduced analytic space admitting a strictly
    plurisubharmonic exhaustion in local ambient embeddings. -/
theorem stein (k : Continuous v) (e : Exhausts v) (s : CkStrictOn A 2 v univ) :
    IsStein A :=
  Runge.stein_of_levels a k e (fun _ => approximate a k e (fun x _ => s x trivial))

end ANNS.ChapterIII.Bumping.Support.Embedded
