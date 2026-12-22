module

public import ANNSUedaBridge.GlobalJetDivision

/-! # ANNS IV.6.7. Linearity and the unitary transition rule of the leading coefficient. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

namespace Line.GlobalJet
variable {m n k : ℕ} {J : Type} {Ω : Set X}

variable (A : System C J Ω) (p : C) (i : J) (hi : p.val ∈ A.domain i)
variable (h : interior C = ∅)

theorem realize (s : layer C n) :
    ev p n s.val = Ideal.Quotient.mk _
      (germ A.toCover i p.val hi ^ n * (divides A p i hi s).choose) :=
  (divides A p i hi s).choose_spec

def coeff (n : ℕ) (h : interior C = ∅) : layer C n →ₗ[ℂ] ℂ where
  toFun s := leading A p i hi s
  map_add' s t := by
    let a := (divides A p i hi s).choose
    let b := (divides A p i hi t).choose
    refine (leading_value A p i hi h (s+t) (a+b) ?_).trans (map_add _ _ _)
    unfold DividesAt
    change ev p n (s.val + t.val) = _
    rw [map_add,realize A p i hi s,realize A p i hi t,mul_add,map_add]
  map_smul' c s := by
    let a := (divides A p i hi s).choose
    refine (leading_value A p i hi h (c • s) (scalar p.val c * a) ?_).trans ?_
    · unfold DividesAt
      change ev p n (c • s.val) = _
      rw [ev_smul,realize A p i hi s,← map_mul,mul_left_comm]
    rw [map_mul]
    rfl

variable [T2Space X]

include h in
theorem coeff_change (ha : A.Order 1) (s : layer C n)
    (j : J) (hj : p.val ∈ A.domain j) :
    leading A p j hj s = A.transition i j p.val ^ n * leading A p i hi s := by
  let g := A.pGerm h i j p.val ⟨hi,hj⟩ * scalar p.val (A.transition i j p.val)
  let a := (divides A p i hi s).choose
  have he : germ A.toCover i p.val hi = g * germ A.toCover j p.val hj := by
    unfold g
    rw [mul_assoc]
    exact A.comparison_relation h i j p.val ⟨hi,hj⟩
  have hv : value p g = A.transition i j p.val := by
    unfold g
    rw [map_mul]
    change (A.ueda h).g i j p.val * A.transition i j p.val = _
    rw [(A.order_iff_on_center h).mp ha i j p.val ⟨p.property,hi,hj⟩,one_mul]
  refine (leading_value A p j hj h s (g^n*a) ?_).trans ?_
  · unfold DividesAt
    have hx : ev p n s.val = Ideal.Quotient.mk _ (germ A.toCover i p.val hi ^ n * a) :=
      realize A p i hi s
    rw [hx,he,mul_pow,mul_comm (g^n),mul_assoc]
  rw [map_mul,map_pow,hv]
  rfl

end Line.GlobalJet

end
end ANNS.ChapterIV.SmoothCurve
