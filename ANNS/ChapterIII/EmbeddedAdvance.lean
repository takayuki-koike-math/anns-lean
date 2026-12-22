module

public import ANNS.ChapterIII.EmbeddedBand

/-! # ANNS III.2.157. A uniform advance and finite control up to critical levels -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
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

namespace Valid
variable [T2Space X] [Finite I] (h : Valid P c d v)

include h
theorem move (J : Finset I) :
    ∃ w, Steps P c d v w ∧ ∀ i ∈ J, ∀ x, 0 < (P i).cutoff x → w x < v x := by
  induction J using Finset.induction_on with
  | empty => exact ⟨_,.start,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨u,r,k⟩ := ih
    obtain ⟨δ,l,g⟩ := (r.valid h).perturb j
    refine ⟨_,.step r j l g,?_⟩
    intro i hi x hx
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact (sub_lt_self (u x) (mul_pos l hx)).trans_le (r.le x)
    exact lt_of_le_of_lt (lower_le (P j) l.le u x) (k _ hi x hx)

/-- A single chain lowers the potential by a uniform amount throughout
    the band, whether or not any level hypersurface is regular. -/
theorem advance :
    ∃ w, Steps P c d v w ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x, v x ∈ Icc c d → w x + ε ≤ v x := by
  let _ := Fintype.ofFinite I
  obtain ⟨u,r,k⟩ := h.move Finset.univ
  refine ⟨u,r,?_⟩
  rcases (v ⁻¹' Icc c d).eq_empty_or_nonempty with z|z
  · exact ⟨1,zero_lt_one,fun x hx => False.elim ((Set.eq_empty_iff_forall_notMem.mp z x) hx)⟩
  obtain ⟨x,hx,q⟩ := (compact_band h.cont h.exhausts c d).exists_isMinOn z
    (h.cont.sub (r.valid h).cont).continuousOn
  obtain ⟨i,t⟩ := h.covers _ hx
  refine ⟨v x - u x,sub_pos.mpr (k i (Finset.mem_univ i) _ t),fun y hy => ?_⟩
  exact add_le_of_le_sub_left (q hy)

theorem controlled (i : t ∈ Icc c d) : Controlled A (sublevel h.cont t) := by
  obtain ⟨w,r,δ,b,l⟩ := h.advance
  refine ⟨h.exhausts t,h.locally_stein i,_,r.bumped h t,?_⟩
  intro x hx
  by_cases j : x ∈ sublevel h.cont t
  · exact (r.bumped h t).le j
  have f : x ∈ frontier (sublevel h.cont t : Set X) := ⟨hx,fun a => j (interior_subset a)⟩
  have y : v x = t := frontier_lt_subset_eq h.cont continuous_const f
  exact lt_of_lt_of_le (lt_add_of_pos_right (w x) b) ((l x (y.symm ▸ i)).trans_eq y)

end Valid

theorem controlled [T2Space X] (k : Continuous v) (e : Exhausts v)
    (s : ∀ x, v x = t → CkStrictAt A 2 v x) : Controlled A (sublevel k t) := by
  obtain ⟨_,_,_,h⟩ := choose_band (c := t) (d := t) k e (fun x i =>
    s x (le_antisymm i.2 i.1))
  exact h.controlled ⟨le_rfl,le_rfl⟩

end ANNS.ChapterIII.Bumping.Support.Embedded
