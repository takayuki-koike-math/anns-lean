module

public import ANNS.ChapterIII.BumpBandStep

/-! # ANNS III.2.181. A uniform positive step across any compact band -/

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

/-- Finite group of bumps, before a level is chosen. -/
inductive Lowerings (P : ι → Site A) (v : X → ℝ) : (X → ℝ) → Prop where
  | start : Lowerings P v v
  | step {w : X → ℝ} (r : Lowerings P v w) (j : ι) (t : ℝ) (ht : 0 < t)
      (g : ∀ i, (P i).Good (lower (P j) t w)) : Lowerings P v (lower (P j) t w)

theorem Lowerings.data [T2Space X] (r : Lowerings P v w) (l : Coordinates A)
    (h : Band P v a b) (d : Continuous v) (e : Exhausts v) :
    Band P w a b ∧ Continuous w ∧ Exhausts w ∧ w ≤ v := by
  induction r with
  | start => exact ⟨h,d,e,le_rfl⟩
  | @step u _ j t ht g ih =>
    exact ⟨ih.1.step j g,continuous_lower l _ t ih.2.1,exhausts_lower _ t ih.2.2.1,
      (lower_le _ ht.le u).trans ih.2.2.2⟩

theorem Band.move [T2Space X] [Finite ι] (l : Coordinates A) (h : Band P v a b)
    (d : Continuous v) (e : Exhausts v) (s : Finset ι) :
    ∃ w, Lowerings P v w ∧ ∀ i ∈ s, ∀ x, 0 < (P i).bump x → w x < v x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,.start,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨u,r,k⟩ := ih
    obtain ⟨m,_,_,z⟩ := r.data l h d e
    have q : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, (P i).Good (lower (P j) t u) :=
      eventually_all.mpr fun i => (P i).perturb (m.good i)
        (P j).bump ((P j).b.smooth_two l)
    obtain ⟨t,ht,g⟩ := (Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)
      (q.filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨_,.step r j t ht g,?_⟩
    intro i hi x hx
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact (sub_lt_self (u x) (mul_pos ht hx)).trans_le (z x)
    exact lt_of_le_of_lt (lower_le (P j) ht.le u x) (k _ hi x hx)

theorem Band.advance [T2Space X] [Finite ι] (l : Coordinates A) (h : Band P v a b)
    (d : Continuous v) (e : Exhausts v) :
    ∃ w, Lowerings P v w ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x, v x ∈ Icc a b → w x + ε ≤ v x := by
  let _ := Fintype.ofFinite ι
  obtain ⟨u,r,k⟩ := h.move l d e Finset.univ
  refine ⟨u,r,?_⟩
  rcases (v ⁻¹' Icc a b).eq_empty_or_nonempty with z|z
  · exact ⟨1,zero_lt_one,fun x hx => False.elim ((Set.eq_empty_iff_forall_notMem.mp z x) hx)⟩
  obtain ⟨x,hx,q⟩ := (compact_band d e a b).exists_isMinOn z
    (d.sub (r.data l h d e).2.1).continuousOn
  obtain ⟨i,t⟩ := h.cover _ hx
  refine ⟨v x - u x,sub_pos.mpr (k i (Finset.mem_univ i) _ t),fun y hy => ?_⟩
  exact add_le_of_le_sub_left (q hy)

end ANNS.ChapterIII.Bumping.Support
