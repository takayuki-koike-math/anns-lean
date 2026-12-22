module

public import ANNS.ChapterIII.FaceCarrier

/-! # Finite nested families of faces and averages of their barycenters -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


namespace Nested

variable {σ τ : Finset (Finset ι)} {s t : Finset ι}
    {w z : Finset ι → ℝ} {c : ℝ}


structure Chain (σ : Finset (Finset ι)) : Prop where
  ne : ∀ s ∈ σ, s.Nonempty
  cmp : ∀ s ∈ σ, ∀ t ∈ σ, s ⊆ t ∨ t ⊆ s

def mean (σ : Finset (Finset ι)) (w : Finset ι → ℝ) (i : ι) :=
  ∑ s ∈ σ, w s * barycenter s i

theorem Chain.mono (h : Chain σ) (hs : τ ⊆ σ) : Chain τ :=
  ⟨fun _ ht => h.ne _ (hs ht),fun _ ht _ hu => h.cmp _ (hs ht) _ (hs hu)⟩

theorem Chain.sub (h : Chain σ) (hs : s ∈ σ) (ht : t ∈ σ)
    (hcard : s.card ≤ t.card) : s ⊆ t :=
  (h.cmp _ hs _ ht).elim id (fun he => (Finset.eq_of_subset_of_card_le he hcard).symm.subset)

theorem Chain.top (h : Chain σ) (hn : σ.Nonempty) :
    ∃ s ∈ σ, ∀ t ∈ σ, t ⊆ s := by
  obtain ⟨s,hs,he⟩ := σ.exists_max_image Finset.card hn
  exact ⟨s,hs,fun t ht => h.sub ht hs (he t ht)⟩

theorem Chain.exposed (h : Chain σ) (hs : s ∈ σ) (hl : ∀ t ∈ σ, t ⊆ s) :
    ∃ i ∈ s, ∀ t ∈ σ, i ∈ t → t = s := by
  cases (σ.erase s).eq_empty_or_nonempty with
  | inl he =>
    obtain ⟨i,hi⟩ := h.ne _ hs
    exact ⟨i,hi,fun t ht _ => by_contra fun hn =>
      (show t ∈ σ.erase s from Finset.mem_erase.mpr ⟨hn,ht⟩) |>
        fun hz => by rw [he] at hz; exact (Finset.notMem_empty _ hz)⟩
  | inr hn =>
    obtain ⟨t,ht,ht'⟩ := (h.mono (Finset.erase_subset _ _)).top hn
    obtain ⟨hts,ht⟩ := Finset.mem_erase.mp ht
    have hh : ¬ s ⊆ t := fun h => hts (Finset.Subset.antisymm (hl t ht) h)
    obtain ⟨i,hi,hit⟩ := Finset.not_subset.mp hh
    exact ⟨i,hi,fun u hu hiu => by_contra fun h =>
      hit (ht' u (Finset.mem_erase.mpr ⟨h,hu⟩) hiu)⟩

theorem mean_subset (hs : σ ⊆ τ) (hw : ∀ a, a ∉ σ → w a = 0) : mean σ w = mean τ w := by
  funext i
  exact Finset.sum_subset hs (fun a _ ha => by rw [hw a ha,zero_mul])

theorem mean_continuous (σ : Finset (Finset ι)) : Continuous (mean σ) := by
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro u _
  exact (continuous_apply u).mul continuous_const

theorem mean_corner (h : Chain σ) (hw : ∀ s ∈ σ, 0 ≤ w s) (hs : s ∈ σ)
    (i : ι) : w s * barycenter s i ≤ mean σ w i :=
  Finset.single_le_sum (f := fun t => w t * barycenter t i)
    (fun t ht => mul_nonneg (hw t ht) ((barycenter_mem _ (h.ne _ ht)).1 _)) hs

theorem mean_zero (hl : ∀ t ∈ σ, t ⊆ s) {i : ι} (hi : i ∉ s) : mean σ w i = 0 :=
  Finset.sum_eq_zero fun t ht => by simp [barycenter,show i ∉ t from mt (@hl t ht i) hi]

theorem mean_face (h : Chain σ) (hw : w ∈ closedFace σ)
    (hl : ∀ t ∈ σ, t ⊆ s) : mean σ w ∈ closedFace s := by
  refine ⟨fun i => Finset.sum_nonneg fun t ht =>
    mul_nonneg (hw.1 t) ((barycenter_mem _ (h.ne _ ht)).1 i),fun _ hi => mean_zero hl hi,?_⟩
  unfold mean
  rw [Finset.sum_comm,← hw.2.2]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.mul_sum,(closedFace_mono (hl _ ht) (barycenter_mem _ (h.ne _ ht))).2.2,mul_one]

theorem mean_carried (h : Chain σ) (hw : Carried w σ)
    (hs : s ∈ σ) (hl : ∀ t ∈ σ, t ⊆ s) : Carried (mean σ w) s :=
  ⟨mean_face h hw.1 hl,fun i hi =>
    (mul_pos (hw.2 _ hs) (barycenter_pos (h.ne _ hs) hi)).trans_le
      (mean_corner h (fun t _ => hw.1.1 t) hs i)⟩

end Nested
end ANNS.ChapterIII.Triangulations
