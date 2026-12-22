module

public import ANNSUedaBridge.HermanAxisExtension

/-! # ANNS III.3.11. A circle diffeomorphism with reciprocal translation number. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem PeriodData.axis_bounded (a : PeriodData A d r F J) (s : SmoothPair V)
    (b : (V:CircleDeg1Lift).translationNumber = A)
    (f : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) :
    ∃ W, BoundedLift W (quotientLift A d F J) A⁻¹ r := by
  obtain ⟨P,p,u⟩ := (a.axis_weld f).normalize s (by rw [b];exact a.pos)
  have j : 0 < (rigid 1:CircleDeg1Lift).translationNumber := by
    rw [rigid,translationNumber_translate]
    exact zero_lt_one
  obtain ⟨Q,q,v⟩ := a.axis_disc.normalize (rigid_smooth 1) j
  have e := p.change_unit q
  exact ⟨e.next A,a.lift_bounded
    (a.axis_identify b f e fun _ i => a.axis_match u v i) (e.unit_number a.long b)⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
