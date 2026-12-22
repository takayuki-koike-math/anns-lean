module

public import ANNSUedaBridge.AffineBand

/-! # ANNS V.4.10. Phragmén–Lindelöf estimate with no bounded-case input. -/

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

/-- One-sided sublinearity, allowing −∞. This suffices in place of a
two-sided little-o estimate. -/
def Sublinear (f : Y → ℝ) (u : Y → WithBot ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y, R ≤ f y → u y ≤ ↑(ε * f y)

open Plurisubharmonic
variable {D : Bundle A B J} {x : X} {y : Y} {u : Y → WithBot ℝ}
namespace Gauge
variable (p : Gauge D)

theorem boundary_bound [PreconnectedSpace X] [T2Space X] [CompactSpace X]
    (hn : ¬ D.HasSection) {r : ℝ} (hr : 0 < r)
    (hu : B.PshOn u {z | r ≤ p.ψ z}) (hs : Sublinear p.ψ u)
    {M : WithBot ℝ} (hm : ∀ z, p.ψ z = r → u z ≤ M)
    (hy : r ≤ p.ψ y) : u y ≤ M := by
  by_contra! he
  obtain ⟨c,hc,he'⟩ := exists_between he
  obtain ⟨d,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hc)
  obtain ⟨e,hew⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt he)
  have hde : d < e := WithBot.coe_lt_coe.mp (he'.trans_eq hew.symm)
  have hpy := hr.trans_le hy
  let b := (e-d) / (2 * p.ψ y)
  have hb : 0 < b := div_pos (sub_pos.mpr hde) (by positivity)
  obtain ⟨R,hR⟩ := hs (b/2) (half_pos hb)
  let s := max (p.ψ y) (max R (-d/(b/2)))
  have hp : p.ψ y ≤ s := le_max_left _ _
  have hR' : R ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hs' : -d ≤ s * (b/2) := (div_le_iff₀ (half_pos hb)).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  have h₁ (z : Y) (hz : p.ψ z = r) : p.tilt u b z ≤ (d : WithBot ℝ) := by
    change u z + ↑(-b * p.ψ z) ≤ (d : WithBot ℝ)
    calc
      _ ≤ (d : WithBot ℝ) + ↑(-b * p.ψ z) := add_le_add ((hm z hz).trans hc.le) le_rfl
      _ ≤ (d : WithBot ℝ) := by
        rw [← WithBot.coe_add,WithBot.coe_le_coe,hz]; nlinarith
  have h₂ (z : Y) (hz : p.ψ z = s) : p.tilt u b z ≤ (d : WithBot ℝ) := by
    change u z + ↑(-b * p.ψ z) ≤ (d : WithBot ℝ)
    refine (add_le_add (hR z (by rwa [hz])) (le_refl (↑(-b * p.ψ z) : WithBot ℝ))).trans ?_
    rw [← WithBot.coe_add,WithBot.coe_le_coe,hz]
    linarith
  have h := p.band hn hr (u := u) (fun z hz => hu z hz.1) b h₁ h₂ hy hp
  change u y + ↑(-b * p.ψ y) ≤ (d : WithBot ℝ) at h
  rw [← hew,← WithBot.coe_add,WithBot.coe_le_coe] at h
  have h' : b * (2 * p.ψ y) = e - d := div_mul_cancel₀ _ (by positivity)
  linarith

end Gauge

end
end ANNS.ChapterV.Affine
