module

public import ANNS.ChapterIII.FaceCarrier

/-! # Affine coordinates on consecutive integer intervals

The mass below each integer threshold is forced by the expectation
when the support has diameter at most one.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


namespace Intervals

variable {s : Finset ι} {w : ι → ℝ} {b : ι → ℕ}

def width (b : ι → ℕ) (s : Finset ι) := ∀ v ∈ s, ∀ u ∈ s, b v ≤ b u + 1

def height (b : ι → ℕ) (s : Finset ι) (w : ι → ℝ) : ℝ :=
  ∑ v ∈ s, w v * (b v : ℝ)

theorem nonneg (b : ι → ℕ) (hw : w ∈ closedFace s) : 0 ≤ height b s w :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (hw.1 _) (Nat.cast_nonneg _))

theorem bound (h : width b s) (hw : w ∈ closedFace s) {v : ι} (hv : v ∈ s) :
    (b v : ℝ) ≤ height b s w + 1 := by
  calc
    _ = ∑ u ∈ s, w u * (b v : ℝ) := by rw [← Finset.sum_mul,hw.2.2,one_mul]
    _ ≤ ∑ u ∈ s, w u * ((b u : ℝ) + 1) := Finset.sum_le_sum (fun u hu =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast h _ hv _ hu) (hw.1 _))
    _ = _ := by simp [height,mul_add,Finset.sum_add_distrib,hw.2.2]

theorem cut (h : width b s) (hw : w ∈ closedFace s) (k : ℕ) :
    (∑ v ∈ s, if b v ≤ k then w v else 0) = min 1 (max 0 ((k : ℝ) + 1 - height b s w)) := by
  by_cases ha : ∀ v ∈ s, b v ≤ k
  · have he : height b s w ≤ (k : ℝ) := calc
      _ ≤ ∑ u ∈ s, w u * (k : ℝ) := Finset.sum_le_sum (fun u hu =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast ha u hu) (hw.1 _))
      _ = _ := by rw [← Finset.sum_mul,hw.2.2,one_mul]
    rw [Finset.sum_congr rfl (fun v hv => ite_eq_left (ha v hv)),hw.2.2,
      min_eq_left (le_max_of_le_right (by linarith))]
  by_cases hb : ∀ v ∈ s, k < b v
  · have he : (k : ℝ) + 1 ≤ height b s w := calc
      _ = ∑ u ∈ s, w u * ((k : ℝ) + 1) := by rw [← Finset.sum_mul,hw.2.2,one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun u hu =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt (hb u hu)) (hw.1 _))
    rw [Finset.sum_eq_zero (fun v hv => ite_eq_right (not_le.mpr (hb v hv))),
      max_eq_left (sub_nonpos.mpr he),min_eq_right zero_le_one]
  obtain ⟨u,hu,hk⟩ := not_forall.mp ha |>.imp fun _ h => not_forall.mp h
  obtain ⟨v,hv,hl⟩ := not_forall.mp hb |>.imp fun _ h => not_forall.mp h
  have hx : (∑ a ∈ s, if b a ≤ k then w a else 0) + height b s w = (k : ℝ) + 1 := by
    unfold height
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ a ∈ s, w a * ((k : ℝ) + 1) := by
        apply Finset.sum_congr rfl
        intro a ha
        have hm := h u hu a ha
        have hn := h a ha v hv
        by_cases he : b a ≤ k
        · rw [ite_eq_left he,show b a = k by omega]
          ring
        rw [ite_eq_right he,show b a = k + 1 by omega,Nat.cast_add,Nat.cast_one,zero_add]
      _ = _ := by rw [← Finset.sum_mul,hw.2.2,one_mul]
  have hp : 0 ≤ ∑ a ∈ s, if b a ≤ k then w a else 0 :=
    Finset.sum_nonneg (fun a _ => ite_nonneg (hw.1 a) le_rfl)
  have ht : (∑ a ∈ s, if b a ≤ k then w a else 0) ≤ 1 :=
    (Finset.sum_le_sum (s := s) (g := w) fun a _ => by split; exacts [le_rfl, hw.1 _]).trans_eq
      hw.2.2
  rw [← eq_sub_iff_add_eq.mpr hx,max_eq_right hp,min_eq_right ht]

theorem atom (s : Finset ι) (w : ι → ℝ) (b : ι → ℕ) (k : ℕ) :
    (∑ v ∈ s, if b v = k+1 then w v else 0) =
      (∑ v ∈ s, if b v ≤ k+1 then w v else 0) - (∑ v ∈ s, if b v ≤ k then w v else 0) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : b v = k+1
  · simp [h]
  simp [h,show b v ≤ k+1 ↔ b v ≤ k by omega]

theorem unique {t : Finset ι} {z : ι → ℝ} (hs : width b s) (ht : width b t)
    (hw : w ∈ closedFace s) (hz : z ∈ closedFace t)
    (he : height b s w = height b t z) (k : ℕ) :
    (∑ v ∈ s, if b v = k then w v else 0) = ∑ v ∈ t, if b v = k then z v else 0 := by
  cases k with
  | zero =>
    have h := cut hs hw 0
    rw [he,← cut ht hz] at h
    simpa using h
  | succ k => rw [atom,atom,cut hs hw,cut hs hw,cut ht hz,cut ht hz,he]

theorem realization {r : ℝ} (hr : 0 ≤ r) :
    ∃ (B : Finset ℕ) (p : ℕ → ℝ), Carried p B ∧ height id B p = r ∧ width id B ∧
      (r = 0 → B = {0}) := by
  let n := ⌊r⌋₊
  let A : Finset ℕ := {n,n+1}
  let p (k : ℕ) := if k = n then (n : ℝ) + 1 - r else if k = n + 1 then r - n else 0
  have ha : p ∈ closedFace A := by
    refine ⟨?_,?_,?_⟩
    · intro k
      exact ite_nonneg (sub_nonneg.mpr (Nat.lt_floor_add_one r).le)
        (ite_nonneg (sub_nonneg.mpr (Nat.floor_le hr)) le_rfl)
    · intro k hk
      simp [A] at hk
      simp [p,hk.1,hk.2]
    simp [A,p]
  obtain ⟨B,hb,hp⟩ := carrier_exists ha
  refine ⟨B,p,hp,?_,?_,?_⟩
  · unfold height
    rw [Finset.sum_subset hb (fun k _ hk => by rw [hp.1.2.1 _ hk,zero_mul])]
    simp [A,p]
    ring
  · intro u hu v hv
    have h := hb hu
    have k := hb hv
    simp [A] at h k
    simp only [id]
    omega
  intro hz
  have he : p ∈ closedFace {0} := by
    refine ⟨ha.1,?_,?_⟩
    · intro k hk
      simp at hk
      simp [p,n,hz,hk]
    simp [p,n,hz]
  exact hp.unique (Carried.single he)

end Intervals
end ANNS.ChapterIII.Triangulations
