module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic

/-! # The admissible radius in the noncompact shrinking argument, ANNS I.8.4

The radius is constructed as the supremum of admissible tube sizes. Positivity
and the 1-Lipschitz estimate are proved, rather than required as external inputs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric

namespace ANNS.TubularRadius

variable {B V C : Type*} [MetricSpace B]
    (π : V → B) (ν : V → ℝ) (F : V → C) (N : Set V)

def tube (y : B) (s : ℝ) : Set V := {v | dist (π v) y<s ∧ ν v<s}

def admissible (y : B) : Set ℝ :=
  {s | 0<s ∧ s≤1 ∧ tube π ν y s ⊆ N ∧ InjOn F (tube π ν y s)}

def radius (y : B) : ℝ := sSup (admissible π ν F N y)

theorem tube_mono (y : B) {s t : ℝ} (hst : s≤t) : tube π ν y s ⊆ tube π ν y t :=
  fun _ h ↦ ⟨h.1.trans_le hst,h.2.trans_le hst⟩

theorem tube_shift (y z : B) {s : ℝ} :
    tube π ν z (s-dist z y) ⊆ tube π ν y s := by
  intro v hv
  exact ⟨by have h := dist_triangle (π v) z y; linarith [hv.1],
    by linarith [hv.2,dist_nonneg (x := z) (y := y)]⟩

theorem admissible_bddAbove (y : B) : BddAbove (admissible π ν F N y) :=
  ⟨1,fun _ h ↦ h.2.1⟩

theorem admissible_nonempty (y : B)
    (h : ∃ s>0,tube π ν y s ⊆ N ∧ InjOn F (tube π ν y s)) :
    (admissible π ν F N y).Nonempty := by
  obtain ⟨s,hs,hsub,hinj⟩ := h
  exact ⟨min s 1,lt_min hs zero_lt_one,min_le_right _ _,
    (tube_mono π ν y (min_le_left _ _)).trans hsub,
    hinj.mono (tube_mono π ν y (min_le_left _ _))⟩

theorem radius_pos (y : B)
    (h : ∃ s>0,tube π ν y s ⊆ N ∧ InjOn F (tube π ν y s)) :
    0<radius π ν F N y := by
  obtain ⟨s,hs⟩ := admissible_nonempty π ν F N y h
  exact hs.1.trans_le (le_csSup (admissible_bddAbove π ν F N y) hs)

theorem radius_le_one (y : B)
    (h : ∃ s>0,tube π ν y s ⊆ N ∧ InjOn F (tube π ν y s)) :
    radius π ν F N y≤1 :=
  csSup_le (admissible_nonempty π ν F N y h) (fun _ hs ↦ hs.2.1)

theorem admissible_of_lt_radius (y : B)
    (h : ∃ s>0,tube π ν y s ⊆ N ∧ InjOn F (tube π ν y s))
    {t : ℝ} (ht : 0<t) (htr : t<radius π ν F N y) :
    t ∈ admissible π ν F N y := by
  obtain ⟨s,hs,hts⟩ := exists_lt_of_lt_csSup (admissible_nonempty π ν F N y h) htr
  exact ⟨ht,hts.le.trans hs.2.1,
    (tube_mono π ν y hts.le).trans hs.2.2.1,
    hs.2.2.2.mono (tube_mono π ν y hts.le)⟩

theorem admissible_shift (y z : B) {s : ℝ}
    (hs : s ∈ admissible π ν F N y) (hd : dist z y<s) :
    s-dist z y ∈ admissible π ν F N z := by
  exact ⟨sub_pos.mpr hd,by linarith [hs.2.1,dist_nonneg (x := z) (y := y)],
    (tube_shift π ν y z).trans hs.2.2.1,
    hs.2.2.2.mono (tube_shift π ν y z)⟩

theorem radius_le_add
    (h : ∀ y,∃ s>0,tube π ν y s ⊆ N ∧ InjOn F (tube π ν y s)) (y z : B) :
    radius π ν F N y ≤ radius π ν F N z + dist y z := by
  apply csSup_le (admissible_nonempty π ν F N y (h y))
  intro s hs
  by_cases hd : dist z y<s
  · have hle := le_csSup (admissible_bddAbove π ν F N z)
      (admissible_shift π ν F N y z hs hd)
    change s-dist z y ≤ radius π ν F N z at hle
    rw [dist_comm z y] at hle
    linarith
  · have hr := radius_pos π ν F N z (h z)
    rw [dist_comm z y] at hd
    linarith

theorem radius_lipschitz
    (h : ∀ y,∃ s>0,tube π ν y s ⊆ N ∧ InjOn F (tube π ν y s)) :
    LipschitzWith 1 (radius π ν F N) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  have hyz := radius_le_add π ν F N h y z
  have hzy := radius_le_add π ν F N h z y
  rw [dist_comm z y] at hzy
  constructor <;> linarith

end ANNS.TubularRadius
