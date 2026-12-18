module

public import Oka.HilbertSamuelStandard

/-! The intrinsic set of standard terms agrees with the independent columns of every finite truncation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
open Submodule
variable {d r n k : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {P : ℕ → Submodule ℂ V} {v : Term d r → V}

theorem under_quotient (L : Submodule ℂ V) (v : Term d r → V) (A : Set (Term d r)) (x : V) :
    L.mkQ x ∈ span ℂ ((L.mkQ ∘ v) '' A) ↔ x ∈ span ℂ (v '' A) ⊔ L := by
  rw [Set.image_comp,← Submodule.map_span,← Submodule.mem_comap,
    Submodule.comap_map_eq,ker_mkQ]

theorem Layers.span_quotient (h : Layers P v) (n : ℕ) :
    span ℂ (((P (n+1)).mkQ ∘ v) '' segment d r n) = ⊤ := by
  rw [Set.image_comp,← Submodule.map_span,map_mkQ_eq_top]
  apply top_unique
  rw [← h.start]
  exact h.into (Nat.zero_le _) le_sup_left (fun t _ l =>
    Submodule.mem_sup_right (subset_span (show v t ∈ v '' segment d r n from ⟨t,l,rfl⟩)))

theorem Layers.truncated (h : Layers P v) {t : Term d r} (l : deg t ≤ n) :
    span ℂ (v '' earlier key (segment d r n) t) ⊔ P (n+1) =
      span ℂ (v '' before t) ⊔ P (deg t+1) := by
  apply le_antisymm
  · refine sup_le_sup (span_mono (image_mono ?_)) (h.anti (Nat.succ_le_succ l))
    exact fun _ z => z.2
  refine sup_le (span_le.mpr ?_) (h.into (Nat.succ_le_succ l) le_sup_right ?_)
  · rintro _ ⟨s,k,rfl⟩
    by_cases j : deg s ≤ n
    · exact Submodule.mem_sup_left (subset_span ⟨s,⟨j,k⟩,rfl⟩)
    · exact Submodule.mem_sup_right (h.anti (Nat.lt_of_not_ge j) (h.order s))
  intro s b c
  exact Submodule.mem_sup_left (subset_span ⟨s,⟨c,(key_lt s t).mpr (Or.inl b)⟩,rfl⟩)

theorem Layers.basis_count (h : Layers P v) (n : ℕ) :
    Module.finrank ℂ (V ⧸ P (n+1)) = count (standard P v) n := by
  refine count_basis key_inj (finite_segment d r n) inter_subset_right ?_ (h.span_quotient n)
  intro t l
  rw [terms,Set.mem_inter_iff,and_iff_left l,standard,mem_ofPred_eq,keep,Function.comp_apply,
    under_quotient,h.truncated l]

theorem realized (h : Layers P v) (t : Translates P v) :
    Realized d r (fun n => Module.finrank ℂ (V ⧸ P (n+1))) :=
  ⟨standard P v,standard_down t,funext fun n => (h.basis_count n).symm⟩
end Oka.Grauert.HilbertSamuel
