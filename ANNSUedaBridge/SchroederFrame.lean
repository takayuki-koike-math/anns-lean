module

public import ANNSUedaBridge.SchroederOverlap

/-! # ANNS IV.7.3. A normalized frame of the completed Ueda line. -/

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
open ANNS.ChapterIII.SmallCycles SmoothCurve
namespace Data
variable (S : Data) (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
variable {n m : ℕ} {a b : ℂ} {x : S.Surface}

open Ueda.Formal

/-- The formal frame of P_f has coefficients wᵢ / H(wᵢ). -/
def formalFrame (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ) :
    S.comparison.FormalFrame S.center where
  unit a := (S.coeff_compatible hu ha a).unit
  eqn := by
    intro a b p hi hj n
    let q := Ideal.Quotient.mk (ideal S.center p.val ^ (n+1))
    change q (S.coeffAt hu ha n p.property (a := a) hi) =
      q (S.comparison.coefficient a b p.val ⟨hi,hj⟩) * q (S.coeffAt hu ha n p.property (a := b) hj)
    rw [← map_mul]
    exact Ideal.Quotient.eq.mpr (S.coeff_overlap hu ha _ p.property hi hj)

theorem frame_jet (a : ℂ) (n : ℕ) (p : S.comparison.patches S.center a) :
    unitJetAt ((S.formalFrame hu ha).unit a) n p =
      Ideal.Quotient.mk (ideal S.center p.val.val ^ (n+1))
        (S.coeffAt hu ha n (a := a) p.val.property p.property) := rfl

theorem frame_zero (a : ℂ) (p : S.comparison.patches S.center a) :
    unitJetAt ((S.formalFrame hu ha).unit a) 0 p = 1 := by
  rw [S.frame_jet,S.coeff_zero,map_one]

theorem formal_trivial (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ) :
    S.comparison.formalClass S.scaled.covers = 1 :=
  (S.comparison.formal_iff S.scaled.covers).mpr ⟨S.formalFrame hu ha⟩

theorem fails_fplb (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
    (hn : ¬ S.germ.Linearizable) : ¬ Line.FPLB S.center := by
  intro h
  have ht := h S.comparison S.scaled.covers (S.formal_trivial hu ha)
  exact hn (S.proposition_4_7_2.1.mpr (S.proposition_4_7_2.2.mpr ht))

end Data

end
end ANNS.ChapterIV.Suspension
