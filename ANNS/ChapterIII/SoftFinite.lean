module

public import ANNS.ChapterIII.SoftSmooth

/-! # ANNS III.2.113, 135. Restricting the regularized maximum to active charts. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open ANNS.RegularizedMax Set Function Filter Topology
open scoped ContDiff Topology Classical

variable {ι X : Type} {s t : Finset ι} {j : ℕ} {u v : ι → ℝ}

theorem softMax_equiv {κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (e : κ ≃ ι) (j : ℕ) (u : ι → ℝ) : softMax j (u ∘ e) = softMax j u := by
  apply softMax_eq
  unfold level
  exact (Fintype.sum_equiv e _
    (fun i => ramp (2 + speed j * (u i - softMax j u))) (fun _ => rfl)).trans (level_eq _ _)

/-- The value on the empty family is a dummy. All uses have a covering index. -/
def finSoft (s : Finset ι) (j : ℕ) (u : ι → ℝ) : ℝ :=
  if _h : Nonempty ↥s then softMax j (fun i : s => u i) else 0

theorem finSoft_eq (hs : s.Nonempty) (j : ℕ) (u : ι → ℝ) :
    let _ := Finset.nonempty_coe_sort.mpr hs
    finSoft s j u = softMax j (fun i : s => u i) := by
  exact dite_eq_left (Finset.nonempty_coe_sort.mpr hs)

theorem finSoft_entry {k : ι} (hk : k ∈ s) (j : ℕ) (u : ι → ℝ) : u k ≤ finSoft s j u := by
  let hs : s.Nonempty := ⟨k,hk⟩
  let _ : Nonempty ↥s := Finset.nonempty_coe_sort.mpr hs
  rw [finSoft_eq hs]
  exact entry_le j (fun i : s => u i) ⟨k,hk⟩

theorem finSoft_mono (hs : s.Nonempty) (h : ∀ i ∈ s, u i ≤ v i) (j : ℕ) :
    finSoft s j u ≤ finSoft s j v := by
  let _ : Nonempty ↥s := Finset.nonempty_coe_sort.mpr hs
  rw [finSoft_eq hs, finSoft_eq hs]
  exact softMax_mono j fun i => h _ i.property

theorem finSoft_decr (hs : s.Nonempty) {l : ℕ} (hl : j ≤ l) (h : ∀ i ∈ s, u i ≤ v i) :
    finSoft s l u ≤ finSoft s j v := by
  let _ : Nonempty ↥s := Finset.nonempty_coe_sort.mpr hs
  apply le_trans (finSoft_mono hs h l)
  rw [finSoft_eq hs, finSoft_eq hs]
  exact softMax_anti _ hl

theorem finSoft_add (hs : s.Nonempty) (j : ℕ) (u : ι → ℝ) (b : ℝ) :
    finSoft s j (fun i => u i + b) = finSoft s j u + b := by
  let _ : Nonempty ↥s := Finset.nonempty_coe_sort.mpr hs
  rw [finSoft_eq hs, finSoft_eq hs]
  exact softMax_add _ _ _

theorem finSoft_level (hs : s.Nonempty) (j : ℕ) (u : ι → ℝ) :
    ∑ i ∈ s, ramp (2 + speed j * (u i - finSoft s j u)) = 1 := by
  let _ : Nonempty ↥s := Finset.nonempty_coe_sort.mpr hs
  rw [finSoft_eq hs, ← Finset.sum_attach s, ← Finset.univ_eq_attach]
  exact level_eq j (fun i : s => u i)

theorem finSoft_delete (hs : s.Nonempty) (hst : s ⊆ t)
    (h : ∀ i ∈ t, i ∉ s → ∃ k ∈ s, u i + width j ≤ u k) :
    finSoft t j u = finSoft s j u := by
  have ht := hs.mono hst
  let _ : Nonempty ↥t := Finset.nonempty_coe_sort.mpr ht
  rw [finSoft_eq ht]
  apply softMax_eq
  unfold level
  rw [Finset.univ_eq_attach]
  change (∑ i ∈ t.attach, (fun k => ramp (2 + speed j * (u k - finSoft s j u))) i.val) = 1
  rw [Finset.sum_attach t (fun k => ramp (2 + speed j * (u k - finSoft s j u)))]
  refine Eq.trans (Finset.sum_subset hst ?_).symm (finSoft_level hs j u)
  intro i hi hni
  obtain ⟨k,hk,hik⟩ := h i hi hni
  have hle := mul_le_mul_of_nonneg_left (hik.trans (finSoft_entry hk j u)) (speed_pos j).le
  apply ramp_zero
  linarith [speed_width j]

theorem finSoft_limit {w : ℕ → ι → ℝ} {k : ι} (hk : k ∈ s)
    (h : ∀ i ∈ s, Tendsto (fun j => w j i) atTop (𝓝 (v i))) (hm : ∀ i ∈ s, v i ≤ v k) :
    Tendsto (fun j => finSoft s j (w j)) atTop (𝓝 (v k)) := by
  have hs : s.Nonempty := ⟨k,hk⟩
  let _ : Nonempty ↥s := Finset.nonempty_coe_sort.mpr hs
  simp only [finSoft_eq hs]
  exact softMax_converges (v := fun i : s => v i) (k := ⟨k,hk⟩)
    (fun i => h _ i.property) (fun i => hm _ i.property)

theorem finSoft_eventually [TopologicalSpace X] {x : X} {f : ι → X → ℝ}
    {k : ι} (hk : k ∈ s) (hst : s ⊆ t) (hc : ∀ i ∈ t, ContinuousAt (f i) x)
    (h : ∀ i ∈ t, i ∉ s → f i x + width j < f k x) :
    ∀ᶠ y in 𝓝 x, finSoft t j (fun i => f i y) = finSoft s j (fun i => f i y) := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ t, i ∉ s → f i y + width j ≤ f k y := by
    apply (eventually_all_finite t.finite_toSet).mpr
    intro i hi
    by_cases h' : i ∈ s
    · exact Eventually.of_forall fun _ hn => (hn h').elim
    filter_upwards [((hc i hi).add continuousAt_const).eventually_lt (hc k (hst hk))
      (h i hi h')] with y hy
    exact fun _ => hy.le
  filter_upwards [he] with y hy
  exact finSoft_delete ⟨k,hk⟩ hst fun i hi hn => ⟨k,hk,hy i hi hn⟩

end ANNS.ChapterIII.MetricRegularization


