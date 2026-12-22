module

public import ANNSUedaBridge.SemipositiveDivergence

/-! # ANNS V.2.1. Regularized maximum on the complement with an exact constant on the exterior. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIII ANNS.ChapterIII.Plurisubharmonic
namespace ANNS.ChapterV.DiscWeights
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4600
variable {X : Type} [TopologicalSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    {Z : Set X} {J : Type} {D : Divisor E Z J}
    {U V W : Set X} {x : X} {u v : X → ℝ} {c : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)
local notation "Iᵣ" => 𝓘(ℝ,E)

open Cartan.Smoothing

omit [TopologicalSpace X] in
theorem cap_high (h : 2 < u x - c) : DiscWeights.cap u c x = u x :=
  kernelOne.regularized_eq_fst (s := (u x,c)) (by simpa using h)

omit [TopologicalSpace X] in
theorem cap_low (h : 2 < c - u x) : DiscWeights.cap u c x = c :=
  kernelOne.regularized_eq_snd (s := (u x,c)) (by simpa using h)

variable [T2Space X] [LocallyCompactSpace X]

/-- Shrink twice. Only the closed annulus between the two neighborhoods
is used to bound the old potential, so the center may be empty. -/
theorem Potential.extend (hc : IsCompact Z) (ho : IsOpen U) (hz : Z ⊆ U)
    (h : Potential E (U \ Z) u) (hd : Diverges Z u) :
    ∃ (v : X → ℝ) (K : Set X) (c : ℝ), IsCompact K ∧ K ⊆ U ∧ Z ⊆ interior K ∧
      Potential E Zᶜ v ∧ v =ᶠ[punctured Z] u ∧ ∀ x ∉ K, v x = c := by
  obtain ⟨L,hL,hi,hs⟩ := exists_compact_between hc ho hz
  obtain ⟨K,hK,hk,hl⟩ := exists_compact_between hc isOpen_interior hi
  have ha : L \ interior K ⊆ U \ Z := fun _ hx => ⟨hs hx.1,fun hz => hx.2 (hk hz)⟩
  obtain ⟨M,hM⟩ := (hL.diff isOpen_interior).bddAbove_image (h.continuous.mono ha)
  let c := M + 3
  let v := fun x => if x ∈ interior L then DiscWeights.cap u c x else c
  have hv : EqOn v (fun _ => c) Kᶜ := by
    intro x hx
    unfold v
    split
    · next h' =>
      have he : u x ≤ M := hM ⟨x,⟨interior_subset h',fun hi' => hx (interior_subset hi')⟩,rfl⟩
      apply cap_low
      unfold c
      linarith
    rfl
  refine ⟨v,K,c,hK,hl.trans (interior_subset.trans hs),hk,?_,?_,fun _ hx => hv hx⟩
  · apply Potential.local_of_eq
    intro x hx
    by_cases h' : x ∈ interior L
    · refine ⟨interior L \ Z,DiscWeights.cap u c,(isOpen_interior.sdiff hc.isClosed),⟨h',hx⟩,
        (h.cap c).mono (sdiff_subset_sdiff_left (interior_subset.trans hs)),?_⟩
      exact fun _ hy => ite_eq_left hy.1
    exact ⟨Kᶜ,_,hK.isClosed.isOpen_compl,fun a => h' (hl a),Potential.const c,hv⟩
  filter_upwards [mem_punctured (isOpen_interior.mem_nhdsSet.mpr hi),
    hd.eventually (eventually_gt_atTop (c+2))] with x hx he
  unfold v
  rw [ite_eq_left hx.1]
  apply cap_high
  linarith

end
end ANNS.ChapterV.DiscWeights
