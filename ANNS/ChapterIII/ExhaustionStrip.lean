module

public import ANNS.ChapterIII.RisingPotential

/-! # ANNS §2.10. Joining smooth strict exhaustions across one strip -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Smoothing

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Metric Filter Mollifier ANNS
variable {U V K : Set (H n)} {x : H n} {r c d b : ℝ} {f g : H n → ℝ}

def splice (v : H n → ℝ) (c : ℝ) (f g : H n → ℝ) (x : H n) :=
  if v x < c - 1/2 then blend f g x else g x

theorem Data.splice_good (a : Data Ω v) (p : Good (below Ω v c) f)
    (q : Good (below Ω v (c+1)) g)
    (s : ∀ x ∈ upto Ω v (c-1/2), c-1 ≤ v x → 2 < g x - f x) :
    Good (below Ω v (c+1)) (splice v c f g) := by
  apply good_local
  intro x hx
  by_cases b : v x < c-1/2
  · have i : x ∈ below Ω v (c-1/2) := ⟨hx.1,b⟩
    have o := a.open_below (c-1/2)
    refine ⟨_,o,i,blend f g,blend_good o (p.mono (below_mono (by linarith)))
      (q.mono (below_mono (by linarith))),?_⟩
    filter_upwards [o.mem_nhds i] with y hy
    exact ite_eq_left hy.2
  · refine ⟨_,a.open_below (c+1),hx,g,q,?_⟩
    have d : c-1 < v x := by linarith
    have t := a.cont.isOpen_inter_preimage Ω.isOpen (isOpen_Ioi (a := c-1))
    filter_upwards [t.mem_nhds ⟨hx.1,d⟩] with y hy
    unfold splice
    split
    · next k => exact blend_right (s y ⟨hy.1,k.le⟩ (show c-1 < v y from hy.2).le)
    · rfl

structure Stage (Ω : Opens (H n)) (v : H n → ℝ) (c : ℝ) (f : H n → ℝ) : Prop where
  good : Good (below Ω v c) f
  large : ∀ x ∈ below Ω v c, Strict.square x ≤ f x ∧ v x ≤ f x

theorem square_nonneg (x : H n) : 0 ≤ Strict.square x :=
  Finset.sum_nonneg fun i _ => sq_nonneg ‖x i‖

theorem first (Ω : Opens (H n)) (v : H n → ℝ) : Stage Ω v 0 Strict.square :=
  ⟨square_good _,fun x hx => ⟨le_rfl,(show v x < 0 from hx.2).le.trans (square_nonneg x)⟩⟩

theorem Stage.extend (p : Stage Ω v c f) (a : Data Ω v) :
    ∃ g : H n → ℝ, Stage Ω v (c+1) g ∧ EqOn g f (upto Ω v (c-2)) := by
  have l : upto Ω v (c-1/2) ⊆ below Ω v c := upto_below (by linarith)
  obtain ⟨B,m⟩ := (a.compact (c-1/2)).exists_bound_of_continuousOn
    (p.good.smooth.continuousOn.mono l)
  obtain ⟨g,q,i,j⟩ := a.separate c (max (max B c) 0)
  have t (x) (hx : x ∈ upto Ω v (c-1/2)) (d : c-1 ≤ v x) : 2 < g x - f x := by
    have e := j x (below_mono (le_add_of_nonneg_right zero_le_one) (l hx)) d
    have b : f x ≤ B := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using m x hx)
    linarith [square_nonneg x,le_max_left B c,le_max_left (max B c) 0]
  refine ⟨splice v c f g,⟨a.splice_good p.good q t,?_⟩,?_⟩
  · intro x hx
    unfold splice
    split
    · next d =>
      obtain ⟨o,u⟩ := p.large x ⟨hx.1,show v x < c by linarith⟩
      exact ⟨o.trans (le_blend _),u.trans (le_blend _)⟩
    · next d =>
      have e := j x hx (by linarith)
      have b := le_max_right (max B c) (0 : ℝ)
      constructor
      · linarith
      · linarith [show v x < c+1 from hx.2,square_nonneg x,le_max_right B c,
          le_max_left (max B c) 0]
  · intro x hx
    have b : v x ≤ c-2 := hx.2
    rw [splice,ite_eq_left (show v x < c-1/2 by linarith)]
    exact blend_left (by linarith [i x hx,(p.large x (upto_below (by linarith) hx)).1])

end ANNS.ChapterIII.Cartan.Smoothing

