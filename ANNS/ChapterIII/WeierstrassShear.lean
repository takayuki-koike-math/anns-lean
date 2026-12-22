module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Order.Field

/-! # Moving a vertical breakpoint with a variable gap

The map fixes the lower half-line, sends the interval from zero to the
old breakpoint linearly onto the new one, and translates the upper ray.
The interval may collapse when both breakpoints vanish simultaneously.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {X : Type} [TopologicalSpace X] {u v : X → ℝ}

namespace VerticalStep

variable {a b t : ℝ}

def piece (a b t : ℝ) : ℝ := min (max t 0) a / a * b

def move (a b t : ℝ) : ℝ := min t 0 + max (t-a) 0 + piece a b t

theorem nonneg (h : (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b)) : 0 ≤ a ∧ 0 ≤ b :=
  h.elim (fun h => ⟨h.1.ge,h.2.ge⟩) (fun h => ⟨h.1.le,h.2.le⟩)

theorem swap_gaps (h : (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b)) :
    (b = 0 ∧ a = 0) ∨ (0 < b ∧ 0 < a) :=
  h.imp (fun e => ⟨e.2,e.1⟩) (fun e => ⟨e.2,e.1⟩)

theorem bounds (h : (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b)) (t : ℝ) :
    0 ≤ piece a b t ∧ piece a b t ≤ b := by
  obtain ⟨ha,hb⟩ := nonneg h
  exact ⟨mul_nonneg (div_nonneg (le_min (le_max_right _ _) ha) ha) hb,
    mul_le_of_le_one_left hb (div_le_one_of_le₀ (min_le_right _ _) ha)⟩

theorem left (h : (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b)) (ht : t ≤ 0) :
    move a b t = t := by
  have ha := (nonneg h).1
  rw [move,min_eq_left ht,max_eq_right (sub_nonpos.mpr (ht.trans ha)),
    piece,max_eq_right ht,min_eq_left ha,zero_div,zero_mul,add_zero,add_zero]

theorem right (h : (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b)) (ht : a ≤ t) :
    move a b t = t - a + b := by
  have h0 := (nonneg h).1.trans ht
  rw [move,min_eq_right h0,max_eq_left (sub_nonneg.mpr ht),zero_add,
    piece,max_eq_left h0,min_eq_right ht]
  rcases h with ⟨_,rfl⟩ | ⟨ha,_⟩
  · rw [mul_zero]
  rw [div_self ha.ne',one_mul]

theorem middle (b : ℝ) (ht : 0 ≤ t) (ha : t ≤ a) : move a b t = t / a * b := by
  rw [move,min_eq_right ht,max_eq_right (sub_nonpos.mpr ha),zero_add,zero_add,
    piece,max_eq_left ht,min_eq_left ha]

theorem undo (h : (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b)) (t : ℝ) :
    move b a (move a b t) = t := by
  have rev := swap_gaps h
  rcases le_or_gt t 0 with ht | ht
  · rw [left h ht,left rev ht]
  rcases le_or_gt a t with ha | ha
  · have hb : b ≤ t - a + b := le_add_of_nonneg_left (sub_nonneg.mpr ha)
    rw [right h ha,right rev hb,add_sub_cancel_right,sub_add_cancel]
  obtain ⟨ha',hb'⟩ := h.resolve_left (fun e => (ht.trans ha).ne' e.1)
  have hm : 0 ≤ t / a * b ∧ t / a * b ≤ b :=
    ⟨mul_nonneg (div_nonneg ht.le ha'.le) hb'.le,
     mul_le_of_le_one_left hb'.le (div_le_one_of_le₀ ha.le ha'.le)⟩
  rw [middle b ht.le ha.le,middle a hm.1 hm.2,
    mul_div_cancel_right₀ _ hb'.ne',div_mul_cancel₀ _ ha'.ne']

theorem continuous_piece {w : X → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hw : Continuous w) (hp : ∀ x, (u x = 0 ∧ v x = 0) ∨ (0 < u x ∧ 0 < v x)) :
    Continuous (fun x => piece (u x) (v x) (w x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases hp x with ⟨_,hb⟩ | ⟨ha,_⟩
  · have he : piece (u x) (v x) (w x) = 0 := by rw [piece,hb,mul_zero]
    change Tendsto _ (𝓝 x) (𝓝 (piece (u x) (v x) (w x)))
    rw [he]
    have hlim : Tendsto v (𝓝 x) (𝓝 0) := by rw [← hb]; exact hv.continuousAt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun y => (bounds (hp y) (w y)).1) (fun y => (bounds (hp y) (w y)).2)
  have hm : Continuous (fun y => min (max (w y) 0) (u y)) := (hw.max continuous_const).min hu
  exact (hm.continuousAt.div hu.continuousAt ha.ne').mul hv.continuousAt

theorem continuous_move (hu : Continuous u) (hv : Continuous v)
    (hp : ∀ x, (u x = 0 ∧ v x = 0) ∨ (0 < u x ∧ 0 < v x)) :
    Continuous (fun p : X × ℝ => (p.1,move (u p.1) (v p.1) p.2)) := by
  have h : Continuous (fun p : X × ℝ => piece (u p.1) (v p.1) p.2) :=
    continuous_piece (hu.comp continuous_fst) (hv.comp continuous_fst) continuous_snd
      (fun p => hp p.1)
  have hl : Continuous (fun p : X × ℝ => min p.2 0) := continuous_snd.min continuous_const
  have hr : Continuous (fun p : X × ℝ => max (p.2 - u p.1) 0) :=
    (continuous_snd.sub (hu.comp continuous_fst)).max continuous_const
  exact continuous_fst.prodMk ((hl.add hr).add h)

end VerticalStep

open VerticalStep

def shear (hu : Continuous u) (hv : Continuous v)
    (hp : ∀ x, (u x = 0 ∧ v x = 0) ∨ (0 < u x ∧ 0 < v x)) : X × ℝ ≃ₜ X × ℝ where
  toFun p := (p.1,move (u p.1) (v p.1) p.2)
  invFun p := (p.1,move (v p.1) (u p.1) p.2)
  left_inv p := Prod.ext rfl (undo (hp p.1) p.2)
  right_inv p := Prod.ext rfl (undo (swap_gaps (hp p.1)) p.2)
  continuous_toFun := continuous_move hu hv hp
  continuous_invFun := continuous_move hv hu (fun x => swap_gaps (hp x))

theorem shear_left (hu : Continuous u) (hv : Continuous v)
    (hp : ∀ x, (u x = 0 ∧ v x = 0) ∨ (0 < u x ∧ 0 < v x)) (x : X) (t : ℝ)
    (ht : t ≤ 0) : shear hu hv hp (x,t) = (x,t) :=
  Prod.ext rfl (VerticalStep.left (hp x) ht)

theorem shear_right (hu : Continuous u) (hv : Continuous v)
    (hp : ∀ x, (u x = 0 ∧ v x = 0) ∨ (0 < u x ∧ 0 < v x)) (x : X) (t : ℝ)
    (ht : u x ≤ t) : shear hu hv hp (x,t) = (x,t - u x + v x) :=
  Prod.ext rfl (VerticalStep.right (hp x) ht)

theorem shear_fst (hu : Continuous u) (hv : Continuous v)
    (hp : ∀ x, (u x = 0 ∧ v x = 0) ∨ (0 < u x ∧ 0 < v x)) (p : X × ℝ) :
    (shear hu hv hp p).1 = p.1 := rfl

end ANNS.ChapterIII.Triangulations.WeierstrassLift
