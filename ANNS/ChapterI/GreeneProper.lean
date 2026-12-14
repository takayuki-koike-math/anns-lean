module

public import ANNS.ChapterI.GreeneLimit
public import ANNS.ChapterI.GreeneInjective

/-! # I.8.66 — preserving properness under the simultaneous perturbation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open Module

variable {M : Type*} [TopologicalSpace M] {H : Submodule ℝ C(M,ℝ)} {k : ℕ}


def Covers (B : Fin k → Blocks H) : Prop :=
  ∀ x,∃ j i,x ∈ (B j).block i

variable [LocallyCompactSpace M]

theorem Blocks.protected_majorant (B : Blocks H)
    (hH : IsClosed (H : Set C(M,ℝ))) {S : Set H} (hs : IsCompact S) :
    ∃ f : H,∀ i,∀ x ∈ B.block i,∀ p ∈ Box (ev H) S k,∀ j,
      (i : ℝ) ≤ (f + p j).val x := by
  have hh (i : ℕ) : ∃ b,∀ x ∈ B.block i,∀ h ∈ S,|ev H x h| ≤ b := by
    obtain ⟨b,hb⟩ := ((B.finite i).prod hs).exists_bound_of_continuousOn
      (ev_joint H).continuousOn
    exact ⟨b,fun x hx h hm ↦ by
      rw [← Real.norm_eq_abs]
      exact hb (x,h) ⟨hx,hm⟩⟩
  choose b hb using hh
  obtain ⟨f,hf⟩ := B.majorant hH (fun i ↦ i + b i)
  refine ⟨f,fun i x hx p hp j ↦ ?_⟩
  have he : |(p j).val x| ≤ b i := hp j x _ (hb i x hx)
  change (i : ℝ) ≤ f.val x + (p j).val x
  linarith [hf i x hx,(abs_le.mp he).1]

omit [LocallyCompactSpace M] in
theorem proper_of_growth (B : Fin k → Blocks H) (hc : Covers B)
    (f : Fin k → H) (hf : ∀ j i,∀ x ∈ (B j).block i,(i : ℝ) ≤ (f j).val x) :
    IsProperMap (realize f) := by
  have hcont : Continuous (realize f) := continuous_pi fun j ↦ (f j).val.continuous
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hcont,?_⟩
  intro K hK
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt b
  have h : IsCompact (⋃ j,⋃ i : Fin n,(B j).block i.val) :=
    isCompact_iUnion fun j ↦ isCompact_iUnion fun i ↦ (B j).finite _
  apply h.of_isClosed_subset (hK.isClosed.preimage hcont)
  intro x hx
  obtain ⟨j,i,hi⟩ := hc x
  have h₁ : (i : ℝ) ≤ ‖realize f x‖ :=
    ((hf j i x hi).trans (le_abs_self _)).trans (norm_le_pi_norm (realize f x) j)
  have hil : (i : ℝ) < n := lt_of_le_of_lt (h₁.trans (hb _ hx)) hn
  exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨⟨i,by exact_mod_cast hil⟩,hi⟩⟩

theorem proper_center (B : Fin k → Blocks H) (hc : Covers B)
    (hH : IsClosed (H : Set C(M,ℝ))) {S : Set H} (hs : IsCompact S) :
    ∃ a : Fin k → H,∀ p ∈ Box (ev H) S k,IsProperMap (realize (a+p)) := by
  choose a ha using fun j ↦ (B j).protected_majorant (k := k) hH hs
  exact ⟨a,fun p hp ↦ proper_of_growth B hc _ (fun j i x hx ↦ ha j i x hx p hp j)⟩

end ANNS.GreeneWu
