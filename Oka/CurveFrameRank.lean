module

public import Oka.CurveLocalRank
public import Oka.CurveIndex
public import Oka.CurveFree

/-! Rank and local freeness in the curve coordinates and in the intrinsic local rank formalism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf
open scoped Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 84000
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable (c : Coordinate B) {M : SheafOfModules.{0} B.R} {p : Y} {r : ℕ}

theorem free_near_iff : FreeNear M p r ↔ LocalRank.FreeNear M p r := by
  constructor
  · rintro ⟨U,h,I,t,s,w,q⟩
    exact ⟨U,h,I,t,w,⟨LocalRank.trivialization s q⟩⟩
  rintro ⟨U,h,I,t,w,⟨e⟩⟩
  exact ⟨U,h,I,t,_,w,LocalRank.frame_of_iso e⟩

theorem rank_of_near (h : LocalRank.FreeNear M p r) : rank c M p = r := by
  rw [rank,defect_zero c (injective_of_free c (free_near_iff.mpr h)),Nat.sub_zero,
    ← LocalRank.curve_size]
  exact LocalRank.size_of_near (unthick B) c.atlas.scalars _ p c.atlas rfl h

theorem defect_iff_free (h : Coherent B.R M) :
    defect c M p = 0 ↔ LocalRank.FreeNear M p (rank c M p) := by
  rw [defect_eq_zero_iff c h,injective_iff_free c h]
  constructor
  · rintro ⟨r,s⟩
    have t := free_near_iff.mp s
    rw [rank_of_near c t]
    exact t
  exact fun v => ⟨_,free_near_iff.mpr v⟩
end Oka.Grauert.Curve
