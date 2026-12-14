module

public import ANNS.ChapterI.CellTransport

/-! # Finite subdivision and compatible path products
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


variable {X G ι : Type*} [TopologicalSpace X] [Group G] {a b c : I}
    {w v : (I → X) → G} {p : I → X} {U : ι → Set X}

/-- Induction with respect to cutting a path inside members of a cover. -/
theorem cut_induction {S : ι → Set I} (ho : ∀ i, IsOpen (S i))
    (hc : ∀ t,∃ i,t ∈ S i) (P : I → Prop) (h₀ : P 0)
    (step : ∀ a b : I, a ≤ b → ∀ i, Icc a b ⊆ S i → P a → P b) : P 1 := by
  obtain ⟨t,ht,hm,⟨n,hn⟩,hs⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval ho (fun s _ ↦ mem_iUnion.mpr (hc s))
  suffices h : ∀ k,P (t k) by rw [← hn n le_rfl]; exact h n
  intro k
  induction k with
  | zero => rwa [ht]
  | succ k ih =>
    obtain ⟨i,hi⟩ := hs k
    exact step _ _ (hm (Nat.le_succ k)) i hi ih

structure Patches (U : ι → Set X) (G : Type*) [Group G] where
  op : ∀ i,IsOpen (U i)
  cover : ∀ x,∃ i,x ∈ U i
  val : ι → (I → X) → G
  flat : ∀ i, FlatOn (U i) (val i)
  agree : ∀ i j (p : I → X),Continuous p → (∀ t,p t ∈ U i) → (∀ t,p t ∈ U j) → val i p = val j p

namespace Patches
variable (H : Patches U G) {f g : I → G}

def Tracks (p : I → X) (f : I → G) (c : I) : Prop :=
  ∀ ⦃a b : I⦄,a ≤ b → b ≤ c → ∀ i, MapsTo p (Icc a b) (U i) → f a * H.val i (seg p a b) = f b

theorem extend_track (hp : Continuous p) (hf : H.Tracks p f a) (hab : a ≤ b)
    (i : ι) (hi : MapsTo p (Icc a b) (U i)) :
    ∃ g, g 0 = f 0 ∧ H.Tracks p g b := by
  let g := fun t ↦ if t ≤ a then f t else f a * H.val i (seg p a t)
  have left : ∀ t,t ≤ a → g t = f t := fun t ht ↦ ite_eq_left ht
  have right : ∀ t,a ≤ t → g t = f a * H.val i (seg p a t) := by
    intro t h
    rcases h.eq_or_lt with rfl|h
    · rw [left _ le_rfl,seg_id,(H.flat i).const _ (hi (left_mem_Icc.mpr hab)),mul_one]
    · exact ite_eq_right h.not_ge
  have after : ∀ {s t : I}, a ≤ s → s ≤ t → t ≤ b → ∀ j,
      MapsTo p (Icc s t) (U j) → g s * H.val j (seg p s t) = g t := by
    intro s t has hst htb j hj
    have ht := hi.mono (Icc_subset_Icc le_rfl htb) (Subset.refl _)
    rw [right s has,right t (has.trans hst),mul_assoc,
      H.agree j i _ (continuous_seg hp s t) (fun x ↦ hj (seg_mem hst x))
        (fun x ↦ ht (Icc_subset_Icc has le_rfl (seg_mem hst x))),
      (H.flat i).part hp ht has hst]
  refine ⟨g,left _ (bot_le),?_⟩
  intro s t hst htb j hj
  rcases le_total t a with hta|hat
  · rw [left _ (hst.trans hta),left _ hta,hf hst hta j hj]
  rcases le_total a s with has|hsa
  · exact after has hst htb j hj
  rw [← (H.flat j).part hp hj hsa hat,← mul_assoc,left s hsa,
    hf hsa le_rfl j (hj.mono (Icc_subset_Icc le_rfl hat) (Subset.refl _)),← left a le_rfl]
  exact after le_rfl hat htb j (hj.mono (Icc_subset_Icc hsa le_rfl) (Subset.refl _))

theorem exists_track (hp : Continuous p) : ∃ f, f 0 = 1 ∧ H.Tracks p f 1 := by
  apply cut_induction (S := fun i ↦ p ⁻¹' U i) (fun i ↦ (H.op i).preimage hp)
    (fun s ↦ H.cover (p s)) (fun t ↦ ∃ f, f 0 = 1 ∧ H.Tracks p f t)
  · refine ⟨fun _ ↦ 1,rfl,?_⟩
    intro s t hst ht i hi
    obtain rfl := (hst.trans ht).antisymm (bot_le)
    obtain rfl := ht.antisymm (bot_le)
    rw [seg_id,(H.flat i).const _ (hi (left_mem_Icc.mpr le_rfl)),one_mul]
  · rintro a b hab i hi ⟨f,h₀,hf⟩
    obtain ⟨g,hg,ht⟩ := H.extend_track hp hf hab i hi
    exact ⟨g,hg.trans h₀,ht⟩

theorem endpoint (hp : Continuous p) (hf : H.Tracks p f 1) (hg : H.Tracks p g 1)
    (h₀ : f 0 = g 0) : f 1 = g 1 := by
  apply cut_induction (S := fun i ↦ p ⁻¹' U i) (fun i ↦ (H.op i).preimage hp)
    (fun s ↦ H.cover (p s)) (fun t ↦ f t = g t) h₀
  intro a b hab i hi h
  rw [← hf hab (le_one _) i hi,← hg hab (le_one _) i hi,h]

end Patches

end ANNS.AlgebraicTopology.Cell
