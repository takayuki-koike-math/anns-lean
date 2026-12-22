module

public import ANNS.ChapterIII.BumpAdvance

/-! # ANNS III.2.181. Factoring restriction through elementary enlargements -/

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

/-- Geometric hypotheses needed for finite-dimensional cohomology
    with coefficients defined on the ambient space. -/
structure Controlled (A : Functions X) (U : Opens X) : Prop where
  compact : IsCompact (closure (U : Set X))
  local_stein : LocallyStein A U
  enlarge : ∃ V : Opens X, Bumped A U V ∧ closure (U : Set X) ⊆ V

theorem Band.controlled [T2Space X] [Finite ι] (l : Coordinates A) (h : Band P v a b)
    (d : Continuous v) (e : Exhausts v) (i : c ∈ Icc a b) : Controlled A (sublevel d c) :=
  ⟨e c,(h.finite_data l d i).1,(h.finite_data l d i).2⟩

theorem controlled_of_strict [T2Space X] (l : Coordinates A)
    (d : Continuous v) (e : Exhausts v) (s : ∀ x, v x = c → CkStrictAt A 2 v x) :
    Controlled A (sublevel d c) := by
  obtain ⟨_,_,P,h⟩ := Band.choose (a := c) (b := c) l d e (fun x i =>
    s x (le_antisymm i.2 i.1))
  exact h.controlled l d e ⟨le_rfl,le_rfl⟩

/-- A single step records both supports. Shrinking the final open set
    and concatenating two chains preserve all the extension assertions. -/
inductive Passage (A : Functions X) : Opens X → Opens X → Prop where
  | refl (U : Opens X) : Passage A U U
  | step {U V : Opens X} {v w : X → ℝ} (s : Site A)
      (u : s.Good v) (i : s.Describes v U)
      (g : s.Good w) (j : s.Describes w V)
      (f : V = U ⊔ (V ⊓ s.dom)) (h : Controlled A V) : Passage A U V
  | shrink {U V W : Opens X} : Passage A U W → U ≤ V → V ≤ W → Passage A U V
  | trans {U V W : Opens X} : Passage A U V → Passage A V W → Passage A U W

theorem Passage.le (r : Passage A U V) : U ≤ V := by
  induction r with
  | refl => exact le_rfl
  | step _ _ _ _ _ f _ => exact le_sup_left.trans_eq f.symm
  | shrink _ i _ _ => exact i
  | trans _ _ i j => exact i.trans j

theorem Lowerings.pass [T2Space X] [Finite ι] (r : Lowerings P v w) (l : Coordinates A)
    (h : Band P v a b) (d : Continuous v) (e : Exhausts v) (i : c ∈ Icc a b) :
    Passage A (sublevel d c) (sublevel (r.data l h d e).2.1 c) := by
  induction r with
  | start => exact .refl _
  | @step u r j t ht g ih =>
    obtain ⟨m,z,q,_⟩ := r.data l h d e
    have y := m.step j g
    have p := continuous_lower l (P j) t z
    have k := y.controlled l p (exhausts_lower _ _ q) i
    have u₀ := (m.prepared z i).valid
    have u₁ := (y.prepared p i).valid
    refine ih.trans (.step (P j) (u₀.good j) (u₀.desc j) (u₁.good j) (u₁.desc j) ?_ k)
    ext x
    change lower (P j) t u x < c ↔ u x < c ∨ lower (P j) t u x < c ∧ x ∈ (P j).dom
    constructor
    · intro r
      by_cases b : (P j).bump x = 0
      · exact Or.inl (by simpa only [lower,b,mul_zero,sub_zero] using r)
      exact Or.inr ⟨r,(P j).b.localized _ b⟩
    rintro (a|a)
    · exact lt_of_le_of_lt (lower_le _ ht.le u x) a
    exact a.1

end ANNS.ChapterIII.Bumping.Support
