module

public import ANNSUeda.Suspension.ScaledOrder
public import ANNSUeda.Suspension.Koenigs

/-! # ANNS IV.7. Linearization, tubular neighbourhoods and the Ueda line for arbitrary multipliers. -/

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

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open SmoothCurve

theorem tubular_linearizes (h : S.Tubular)
    {J : Type} {V : Set S.Surface} {A : System S.center J V} (ha : A.Order 1) : A.Linearizes := by
  obtain ⟨F,G,⟨H⟩⟩ := S.tubular_maps h
  exact PairMap.linearizes _ S.smooth S.compact ha S.scaled_model_linear H

theorem linearizable_of_frame {J : Type} {V : Set S.Surface} {A : System S.center J V}
    (ha : A.Order 1) (h : (A.ueda S.thin).TrivialNear S.center) : S.germ.Linearizable := by
  by_cases hu : ‖S.μ‖ = 1
  · exact (S.unitary_comparison_iff hu ha).mpr h
  exact Koenigs.linearizable S.germ hu

/-- All three implications for any choice of unitary comparison. -/
theorem comparison_4_7_2 {J : Type} {V : Set S.Surface} {A : System S.center J V}
    (ha : A.Order 1) : (S.germ.Linearizable ↔ S.Tubular) ∧
      (S.Tubular ↔ (A.ueda S.thin).TrivialNear S.center) := by
  have hf : S.Tubular → (A.ueda S.thin).TrivialNear S.center :=
    fun h => System.frame_of_linearizes S.thin (S.tubular_linearizes h ha)
  have hg := S.linearizable_of_frame ha
  exact ⟨⟨S.tubular_of_linearizable,hg ∘ hf⟩,⟨hf,S.tubular_of_linearizable ∘ hg⟩⟩

/-- IV.7.2 on the neighbourhood germ, with the explicit holomorphic
unitarization of the transverse normal cocycle. -/
theorem proposition_4_7_2 : (S.germ.Linearizable ↔ S.Tubular) ∧
    (S.Tubular ↔ S.comparison.TrivialNear S.center) :=
  S.comparison_4_7_2 S.scaled_order

theorem class_beta_iff :
    Ueda.Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) S.Surface S.center ↔
    S.germ.Linearizable := by
  rw [← System.linearizes_iff S.smooth S.compact S.scaled_order,
    ← System.ueda_trivial_iff S.smooth S.compact S.scaled_order S.thin]
  exact (S.proposition_4_7_2.1.trans S.proposition_4_7_2.2).symm

end Data

end
end ANNS.ChapterIV.Suspension
