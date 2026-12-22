module

public import ANNS.ChapterIII.DiskTraceFilling

/-! # ANNS III.2.88. A single low value forces a definite loss in the filled-in trace. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open Parametrization Oka.FiniteMap
namespace Piece
variable {P : Piece n} {y : P.Base}

theorem total_at_member (hu : Tests U u) (hx : x ∈ P.Z) (hd : P.π x ∈ P.D)
    (h : ∀ᶠ w in 𝓝 (P.π x), ∀ z ∈ P.fiber w, z ∈ U ∧ u z ≤ c) :
    P.total u x ≤ (((P.q - 1 : ℝ) * c + u x : ℝ) : WithBot ℝ) := by
  apply fill_le_real
  intro b hb
  have hi := h.self_of_nhds x ⟨hx,rfl⟩
  have hv := eventually_nhdsWithin_iff.mp
    (hu.upper x hi.1 (b - (P.q - 1 : ℝ) * c) (by linarith))
  have hl := P.data.lifts _ hd x ⟨hx,rfl⟩ hv
  filter_upwards [h,hl] with w hw he hr
  obtain ⟨z,hz,hz'⟩ := he
  apply WithBot.coe_le_coe.mpr
  apply (trace_le_at hr (u := u) (fun a ha => (hw a ha).2) hz).trans
  linarith [hz' (hw z hz).1]

theorem Single.nearby (hx : P.Single x) (hu : Tests U u)
    (hi : ∀ᶠ z in 𝓝 x, z ∈ P.Z → z ∈ U) (hc : u x < c) :
    ∀ᶠ z in 𝓝 x, P.total u z ≤ ((P.q * c : ℝ) : WithBot ℝ) ∧
      (z ∈ P.Z → P.total u z ≤ (((P.q - 1 : ℝ) * c + u z : ℝ) : WithBot ℝ)) ∧
      (P.Single z → P.total u z = ((P.q * u z : ℝ) : WithBot ℝ)) := by
  have hl : P.total u x < ((P.q * c : ℝ) : WithBot ℝ) := by
    rw [hx.total_eq hu hi]
    exact WithBot.coe_lt_coe.mpr
      (mul_lt_mul_of_pos_left hc (by exact_mod_cast P.pos))
  have ht := hx.projection.continuousAt.eventually
    ((P.data.base.eventually_mem hx.base).and (hx.control hu hi hc).eventually_nhds)
  filter_upwards [ht,hi.eventually_nhds,(hx.total_ps hu hi).upper _ hl]
    with y hy hi' hl'
  exact ⟨hl'.le,fun h => total_at_member hu h hy.1 hy.2,fun hs => hs.total_eq hu hi'⟩

end Piece

end ANNS.ChapterIII.DiskExtension
