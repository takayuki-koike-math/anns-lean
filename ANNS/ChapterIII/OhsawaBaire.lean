module

public import ANNS.ChapterIII.OhsawaFiniteDolbeault

/-! # ANNS III.2.196. Successive choices of nonmeagre sets with uniform local bounds. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1830000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4800
open Filter Set Function Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [NormedSpace ℂ E] in
theorem nonmeagre_piece {T : Set E} (h : ¬ IsMeagre T)
    (B : ℕ → Set E) (d : ∀ x, ∃ m, x ∈ B m) :
    ∃ m, ¬ IsMeagre (T ∩ B m) := by
  by_contra! u
  apply h
  apply IsMeagre.mono _ (isMeagre_iUnion u)
  exact fun x hx => mem_iUnion.mpr ((d x).imp fun _ h' => ⟨hx,h'⟩)

omit [NormedSpace ℂ E] in
theorem nonmeagre_chain {T : Set E} (h : ¬ IsMeagre T)
    (B : ℕ → ℕ → Set E) (d : ∀ k x, ∃ m, x ∈ B k m) :
    ∃ S : ℕ → Set E, (∀ i, ¬ IsMeagre (S i)) ∧ (∀ i, S i ⊆ T) ∧
      ∀ k, ∃ m, ∀ᶠ i in atTop, S i ⊆ B k m := by
  let N := {U : Set E // ¬ IsMeagre U}
  have shrink (i : ℕ) (U : N) := nonmeagre_piece U.property (B i) (d i)
  let u : ℕ → N := Nat.rec ⟨T,h⟩ (fun i U =>
    ⟨U.val ∩ B i (shrink i U).choose,(shrink i U).choose_spec⟩)
  have a : Antitone (fun i => (u i).val) :=
    antitone_nat_of_succ_le (fun _ => inter_subset_left)
  refine ⟨fun i => (u i).val,fun i => (u i).property,fun i => a (Nat.zero_le i),fun k =>
    ⟨(shrink k (u k)).choose,?_⟩⟩
  filter_upwards [eventually_ge_atTop (k+1)] with i hi
  exact (a hi).trans inter_subset_right

theorem scaled_differences {S : Set E} (h : ¬ IsMeagre S) {c : ℂ} (e : c ≠ 0) :
    closure {z | ∃ x ∈ S, ∃ y ∈ S, c • (x-y) = z} ∈ 𝓝 (0 : E) := by
  have ne : (interior (closure S)).Nonempty := by
    by_contra u
    exact h (IsNowhereDense.isMeagre (not_nonempty_iff_eq_empty.mp u))
  obtain ⟨t,ht⟩ := ne
  obtain ⟨y,hy,ys⟩ := mem_closure_iff.mp (interior_subset ht) _ isOpen_interior ht
  have m : ∀ᶠ z : E in 𝓝 0, c⁻¹ • z + y ∈ closure S := by
    have ct : Continuous (fun z : E => c⁻¹ • z + y) := by fun_prop
    exact (ct.tendsto _).eventually (isOpen_interior.eventually_mem
      (by simpa only [smul_zero,zero_add] using hy) |>.mono (fun _ h => interior_subset h))
  filter_upwards [m] with z hz
  have w := mem_closure_image (f := fun x : E => c • (x-y)) (by fun_prop) hz
  rw [add_sub_cancel_right,smul_inv_smul₀ e] at w
  exact closure_mono (by rintro _ ⟨x,hx,rfl⟩; exact ⟨x,hx,y,ys,rfl⟩) w

end ANNS.ChapterIII.Ohsawa.ClosedRange
