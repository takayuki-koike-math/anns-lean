module

public import ANNSUedaBridge.AffineRecovery

/-! # ANNS V.4.10. A quadratic base test strictly negative on the frontier. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

variable {D : Bundle A B J} {p : Gauge D} {x t : X} {y : Y}
namespace Gauge
namespace Frame
variable (S : Frame p x)

open Calculus
structure Window (S : Frame p x) where
  K : Set X
  compact : IsCompact K
  center : x ∈ interior K
  inside : K ⊆ S.V
  small : ∀ t ∈ K, ‖S.Z t‖ ≤ 1 ∧ ‖S.F t‖ ≤ 1
  M : ℝ
  nonneg : 0 ≤ M
  boundary : ∀ t ∈ K, t ∉ interior K → base S.Z S.F M 1 t < 0

theorem window [PreconnectedSpace X] [CompactSpace X] [T2Space X] (hn : ¬ D.HasSection) :
    Nonempty (Window S) := by
  have ht : ∀ᶠ t in 𝓝 x, t ∈ S.V ∧ ‖S.Z t‖ ≤ 1 ∧ ‖S.F t‖ ≤ 1 ∧ (S.F t = 0 → t = x) := by
    have hz := (S.good _ S.mem).continuousAt.norm
    have hf := (S.good_F S.mem).continuousAt.norm
    filter_upwards [S.V.isOpen.mem_nhds S.mem,S.isolated hn,
      hz.eventually (Iio_mem_nhds (show ‖S.Z x‖ < 1 by simp [S.zero])),
      hf.eventually (Iio_mem_nhds (show ‖S.F x‖ < 1 by simp [S.zero_F]))] with t a b c d
    exact ⟨a,le_of_lt c,le_of_lt d,b⟩
  obtain ⟨K,hk,hd,hi⟩ := exists_mem_nhds_isClosed_subset ht
  have hc : x ∈ interior K := mem_interior_iff_mem_nhds.mpr hk
  have h (t) (h : t ∈ K \ interior K) : S.F t ≠ 0 :=
    fun e => h.2 ((hi h.1).2.2.2 e ▸ hc)
  have hu : ContinuousOn (fun t => 2 / ‖S.F t‖^2) (K \ interior K) := fun t hm =>
    (continuousAt_const.div (((S.good_F (hi hm.1).1).continuousAt.norm).pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (h t hm)))).continuousWithinAt
  obtain ⟨C,hC⟩ := (hd.isCompact.diff isOpen_interior).bddAbove_image hu
  let M := max C 0 + 1
  refine ⟨⟨K,hd.isCompact,hc,fun _ e => (hi e).1,fun _ e =>
    ⟨(hi e).2.1,(hi e).2.2.1⟩,M,by unfold M; positivity,?_⟩⟩
  intro t hm hh
  have e : t ∈ K \ interior K := ⟨hm,hh⟩
  have hp : 0 < ‖S.F t‖ := norm_pos_iff.mpr (h t e)
  have hb : 2 / ‖S.F t‖^2 < M :=
    (hC (mem_image_of_mem _ e)).trans_lt ((le_max_left C 0).trans_lt (lt_add_one _))
  have hm' := (div_lt_iff₀ (pow_pos hp 2)).mp hb
  change 1 + ‖S.Z t‖^2 + -M * ‖S.F t‖^2 < 0
  nlinarith [(hi hm).2.1,norm_nonneg (S.Z t)]

end Frame
end Gauge

end
end ANNS.ChapterV.Affine
