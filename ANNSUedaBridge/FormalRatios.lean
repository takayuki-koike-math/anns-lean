module

public import ANNSUedaBridge.FormalLocalLifts

/-! # ANNS IV.6.15, arbitrary dimension. Normalizing transitions by a finite frame -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

variable {I K : Type} {J : DefiningIdeal L.object}

namespace Transition
variable {P : Transition L I}

variable {a : Frame P J n}

namespace Lift
variable {i j k : I} (s : Lift a i) (t : Lift a j) (r : Lift a k)

def ratio : X → ℂ := P.g i j * t.f / s.f

theorem ratio_at (x : X) : s.ratio t x = P.g i j x * t.f x / s.f x := rfl

theorem ratio_good (hs : x ∈ s.V) (ht : x ∈ t.V) : L.Good (s.ratio t) x :=
  good_div (good_mul (P.hol _ _ _ (s.le hs) (t.le ht)) (t.hol _ ht)) (s.hol _ hs) (s.ne _ hs)

theorem ratio_ne (hs : x ∈ s.V) (ht : x ∈ t.V) : s.ratio t x ≠ 0 :=
  div_ne_zero (mul_ne_zero (P.ne _ _ _ (s.le hs) (t.le ht)) (t.ne _ ht)) (s.ne _ hs)

theorem ratio_one (hx : x ∈ J.support) (hs : x ∈ s.V) (ht : x ∈ t.V) :
    s.ratio t x = 1 := by
  rw [ratio_at,div_eq_iff (s.ne _ hs),one_mul,t.value hx ht,s.value hx hs]
  exact a.ratio i j hx (s.le hs) (t.le ht)

theorem ratio_law (hs : x ∈ s.V) (ht : x ∈ t.V) (hr : x ∈ r.V) :
    s.ratio t x * t.ratio r x = s.ratio r x := by
  rw [ratio_at,ratio_at,ratio_at,← P.law _ _ _ x (s.le hs) (t.le ht) (r.le hr)]
  have b := s.ne x hs
  have c := t.ne x ht
  field_simp

/-- The normalized transition is 1 modulo the prescribed thickening. -/
theorem ratio_order (hx : x ∈ J.support) (hs : x ∈ s.V) (ht : x ∈ t.V) :
    proj J n x (germ L x (s.ratio t)) = 1 := by
  apply ((germ_unit (s.hol _ hs) (s.ne _ hs)).map (proj J n x)).mul_left_cancel
  rw [mul_comm,← map_mul,ratio,germ_div_mul
    (good_mul (P.hol _ _ _ (s.le hs) (t.le ht)) (t.hol _ ht)) (s.hol _ hs) (s.ne _ hs),
    germ_mul (P.hol _ _ _ (s.le hs) (t.le ht)) (t.hol _ ht),map_mul,mul_one,
    t.represents x hx ht,s.represents x hx hs]
  exact a.glues _ _ _ _ _ _

end Lift
end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
