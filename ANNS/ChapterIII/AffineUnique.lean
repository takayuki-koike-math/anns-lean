module

public import ANNS.ChapterIII.AffineFlags

/-! # A chain of face centers has unique barycentric coordinates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology Filter ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Walls

variable {A : Walls E J} {x y z : E} {i j : J} {p q : A.Label}

variable {s t : Finset A.Label} {w z : A.Label → ℝ}


theorem coeff_le (hc : Chain s) (hz : ∀ p ∈ t, 0 < z p)
    (hs : q ∈ s) (hl : ∀ p ∈ s, p ≤ q) (ht : q ∈ t) (hr : ∀ p ∈ t, p ≤ q)
    (he : ∑ p ∈ s, w p = ∑ p ∈ t, z p) (hb : weight s w = weight t z) :
    z q ≤ w q := by
  by_cases hn : (s.erase q).Nonempty
  · obtain ⟨u,hu,hu'⟩ := (hc.mono (Finset.erase_subset _ _)).top hn
    obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hu
    have hh : ¬ q.val ⊆ u.val := fun e => hne (le_antisymm (hl u hu) e)
    obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp hh
    have hw : weight s w i = w q * A.test i (center q) := by
      apply Finset.sum_eq_single_of_mem q hs
      intro p hp hn
      have hi' : i ∉ p.val := fun h => hi' (hu' p (Finset.mem_erase.mpr ⟨hn,hp⟩) h)
      rw [zero_on (hl p hp) hi hi',mul_zero]
    have h := weight_lb hz ht hr hi
    rw [← hb,hw] at h
    exact le_of_mul_le_mul_right h ((positive_center _).mpr hi)
  have hw : ∑ p ∈ s, w p = w q := by
    rw [← Finset.add_sum_erase _ _ hs, Finset.not_nonempty_iff_eq_empty.mp hn,
      Finset.sum_empty,add_zero]
  exact (Finset.single_le_sum (fun p hp => (hz p hp).le) ht).trans_eq (he.symm.trans hw)

theorem recover {s t : Finset A.Label} (hc : Chain s) (kc : Chain t)
    (hw : ∀ p ∈ s, 0 < w p) (hz : ∀ p ∈ t, 0 < z p)
    (he : ∑ p ∈ s, w p = ∑ p ∈ t, z p) (hb : weight s w = weight t z) :
    s = t ∧ ∀ p ∈ s, w p = z p := by
  rcases s.eq_empty_or_nonempty with rfl|hn
  · have ht : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp
      (fun h => (Finset.sum_pos hz h).ne (by simpa using he))
    simp [ht]
  have hn' : t.Nonempty := by
    by_contra h
    exact (Finset.sum_pos hw hn).ne' (he.trans (by rw [Finset.not_nonempty_iff_eq_empty.mp h,
      Finset.sum_empty]))
  obtain ⟨p,hp,hl⟩ := hc.top hn
  obtain ⟨q,hq,hr⟩ := kc.top hn'
  have hpq : p = q := by
    apply Subtype.ext
    ext i
    rw [← active hw hp hl i,← active hz hq hr i,hb]
  subst q
  have hwp := le_antisymm (coeff_le kc hw hq hr hp hl he.symm hb.symm)
    (coeff_le hc hz hp hl hq hr he hb)
  have he' : ∑ u ∈ s.erase p, w u = ∑ u ∈ t.erase p, z u := by
    rw [← Finset.add_sum_erase _ _ hp,← Finset.add_sum_erase _ _ hq,hwp] at he
    exact add_left_cancel he
  have hb' : weight (s.erase p) w = weight (t.erase p) z := by
    funext i
    have h := congrFun hb i
    unfold weight at h ⊢
    rw [← Finset.add_sum_erase _ _ hp,← Finset.add_sum_erase _ _ hq,hwp] at h
    exact add_left_cancel h
  obtain ⟨ha,hb⟩ := recover (hc.mono (Finset.erase_subset _ _)) (kc.mono (Finset.erase_subset _ _))
    (fun a hu => hw a (Finset.mem_erase.mp hu).2) (fun a hu => hz a (Finset.mem_erase.mp hu).2) he' hb'
  constructor
  · simpa only [Finset.insert_erase hp,Finset.insert_erase hq] using congrArg (insert p) ha
  intro a ha
  by_cases h : a = p
  · exact h ▸ hwp
  exact hb a (Finset.mem_erase.mpr ⟨h,ha⟩)
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem hp

theorem unique (h : Chain s) (k : Chain t) (hw : w ∈ closedFace s)
    (hz : z ∈ closedFace t) (he : value s w = value t z) : w = z := by
  obtain ⟨s',hs,hw'⟩ := carrier_exists hw
  obtain ⟨t',ht,hz'⟩ := carrier_exists hz
  rw [← value_subset hs hw'.1.2.1,← value_subset ht hz'.1.2.1] at he
  have hb : weight s' w = weight t' z := by
    funext i
    rw [← test_value hw'.1,← test_value hz'.1,he]
  obtain ⟨rfl,hh⟩ := recover (h.mono hs) (k.mono ht) hw'.2 hz'.2
    (hw'.1.2.2.trans hz'.1.2.2.symm) hb
  funext a
  by_cases ha : a ∈ s'
  · exact hh _ ha
  exact (hw'.1.2.1 _ ha).trans (hz'.1.2.1 _ ha).symm

end Walls
end ANNS.ChapterIII.Triangulations
