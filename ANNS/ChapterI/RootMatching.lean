module

public import ANNS.ChapterI.RootDiskStability

/-! # Exercise I.1(ii). Matching in disjoint disks, with repeated roots allowed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.RootContinuity.Rouche

open Filter Topology Complex Metric Polynomial
open scoped BigOperators
variable {n : ℕ}

theorem count_card (z : Fin n → ℂ) (a : ℂ) (r : ℝ) :
    diskCount z a r=Fintype.card {i // dist (z i) a < r} := by
  rw [diskCount,Finset.sum_boole,Fintype.card_subtype,Nat.cast_id]

theorem matching (z w : Fin n → ℂ) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ i j,z i ≠ z j → 2*r < dist (z i) (z j))
    (hc : ∀ i,diskCount z (z i) r=diskCount w (z i) r) :
    ∃ σ : Equiv.Perm (Fin n),dist (w ∘ σ) z < r := by
  classical
  let A (a : range z) := {i // dist (z i) a.val < r}
  let B (a : range z) := {i // dist (w i) a.val < r}
  have he (a : range z) : Fintype.card (A a)=Fintype.card (B a) := by
    obtain ⟨i,hi⟩ := a.property
    simpa only [A,B,hi,count_card] using hc i
  let e (a : range z) := Fintype.equivOfCardEq (he a)
  let f (i : Fin n) : range z := ⟨z i,mem_range_self i⟩
  let k (i : Fin n) : A (f i) := ⟨i,by change dist (z i) (z i) < r; rwa [dist_self]⟩
  let p (i : Fin n) := (e (f i) (k i)).val
  have hd (i : Fin n) : dist (w (p i)) (z i) < r := (e (f i) (k i)).property
  have hi : Injective p := by
    intro i j hij
    have hz : z i=z j := by
      by_contra h
      have h₁ := hd i
      rw [hij,dist_comm] at h₁
      linarith [dist_triangle (z i) (w (p j)) (z j),hd j,hsep i j h]
    have eq (a b : range z) (u : A a) (v : A b) (hab : a=b)
        (h : (e a u).val=(e b v).val) : u.val=v.val := by
      subst b
      rw [(e a).injective (Subtype.ext h)]
    exact eq (f i) (f j) (k i) (k j) (Subtype.ext hz) hij
  exact ⟨Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hi,rfl⟩),
    (dist_pi_lt_iff hr).mpr hd⟩

theorem eventually_match (z : Fin n → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 (coefficients z),∀ w : Fin n → ℂ,coefficients w=b →
      ∃ σ : Equiv.Perm (Fin n),dist (w ∘ σ) z < ε := by
  have h : ∀ᶠ r : ℝ in 𝓝 0,∀ i j,z i ≠ z j → 2*r < dist (z i) (z j) := by
    refine eventually_all.mpr (fun i ↦ eventually_all.mpr (fun j ↦ ?_))
    by_cases h : z i=z j
    · exact Eventually.of_forall (by simp [h])
    · have ht := (continuous_const.mul continuous_id : Continuous (fun x : ℝ ↦ 2*x)).continuousAt
        (x:=0) |>.eventually (gt_mem_nhds (show 2*(0:ℝ) < dist (z i) (z j) by
          simpa using dist_pos.mpr h))
      exact ht.mono (fun _ ht' _ ↦ ht')
  have h' : ∀ᶠ r in 𝓝[>] (0:ℝ),0 < r ∧ r < ε ∧ ∀ i j,z i ≠ z j → 2*r < dist (z i) (z j) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε),eventually_nhdsWithin_of_eventually_nhds h]
      with x hx hεx hs using ⟨hx,hεx,hs⟩
  obtain ⟨r,hr,hε',hsep⟩ := h'.exists
  have hs (i j : Fin n) : z j ∉ sphere (z i) r := by
    rw [mem_sphere]
    by_cases he : z j=z i
    · rw [he,dist_self]
      exact ne_of_lt hr
    · exact ne_of_gt (lt_trans (by change r < 2*r; linarith [show 0 < r from hr]) (hsep j i he))
  filter_upwards [eventually_all.mpr (fun i ↦ stable_disk z (z i) hr (hs i))] with b hb
  intro w hw
  obtain ⟨σ,hσ⟩ := matching z w hr hsep (fun i ↦ hb i w hw)
  exact ⟨σ,hσ.trans hε'⟩

end ANNS.RootContinuity.Rouche
