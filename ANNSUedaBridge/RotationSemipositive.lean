module

public import ANNSUedaBridge.RotationProfile

/-! # ANNS V.3.6. The three equivalent properties for every multiplier. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Horizontal
namespace Data
variable (S : Data) {z w a : ℂ} {p : ℂ × ℂ} {ψ : S.Surface → ℝ}

/-- A psh potential off the curve, with a continuous logarithmic correction
required only for its maximum over the real period. -/
def HasPole : Prop := ∃ ψ : S.Surface → ℝ, ContinuousOn ψ S.centerᶜ ∧
  On (ℂ × ℂ) S.centerᶜ (Plurisubharmonic.Plane.ofReal ψ) ∧ LogPole (S.profile ψ)

theorem hasPole_of_semipositive (hw : S.Semipositive) : S.HasPole := by
  obtain ⟨φ,h⟩ := hw
  have ht := S.exterior_potential h
  exact ⟨φ none,ht.continuous,ht.psh,S.log_pole h⟩

theorem linearizable_iff_hasPole : S.germ.Linearizable ↔ S.HasPole := by
  refine ⟨fun h => S.hasPole_of_semipositive (S.semipositive_of_linearizable h),?_⟩
  rintro ⟨ψ,hc,hp,hl⟩
  exact S.linearizable_of_pole hc hp hl

theorem linearizable_of_semipositive (hw : S.Semipositive) : S.germ.Linearizable :=
  S.linearizable_iff_hasPole.mpr (S.hasPole_of_semipositive hw)

/-- ANNS v1.2 V.3.6 (i)–(iii), including all irrational rotations. -/
theorem corollary_3_6_i_iii :
    (S.germ.Linearizable ↔ S.Semipositive) ∧ (S.Semipositive ↔ S.Tubular) := by
  have he : S.germ.Linearizable ↔ S.Semipositive :=
    ⟨S.semipositive_of_linearizable,S.linearizable_of_semipositive⟩
  exact ⟨he,he.symm.trans S.proposition_4_7_2.1⟩

theorem linearizable_iff_near : S.germ.Linearizable ↔ S.divisor.Near :=
  S.corollary_3_6_i_iii.1.trans (proposition_2_1 S.divisor S.compact)

theorem non_linearizable (h : ¬ S.germ.Linearizable) :
    ¬ S.Semipositive ∧ ¬ S.divisor.Near ∧ ¬ S.HasPole ∧ ¬ S.Tubular :=
  ⟨S.corollary_3_6_i_iii.1.not.mp h,S.linearizable_iff_near.not.mp h,
    S.linearizable_iff_hasPole.not.mp h,S.proposition_4_7_2.1.not.mp h⟩

end Data

end
end ANNS.ChapterIV.Suspension
