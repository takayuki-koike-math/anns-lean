module

public import ANNSUedaBridge.GermSubsheaf
public import ANNSUedaBridge.JetFramePrescribed
public import ANNSUedaBridge.JetLiftRepresent

/-! # ANNS IV.6.8. The last nonzero ideal layer is square-zero. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 465000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
namespace Line
variable {m n : ℕ} {I J K H : Type} {U : J → Set X} {P : Line U}

namespace InfinitesimalLayer

abbrev R (p : C) (n : ℕ) := PointRing (E := ℂ × ℂ) C n p
abbrev S (V : Opens C) (n : ℕ) := Section (E := ℂ × ℂ) C n V
abbrev lower (p : C) (n : ℕ) : R p (n+1) →+* R p n :=
  pointTruncate C (Nat.le_succ n) p

def jets (C : Set X) (n : ℕ) : Coeff (fun p : C => R p n) where
  toLocalPredicate := localPredicate C n
  zero_mem V := (0 : S V n).property
  add_mem := local_add C n
  neg_mem := local_neg C n

/-- The sheaf I^(n+1)/I^(n+2), as the subgroup of (n+1)-jets restricting to zero. -/
def degree (C : Set X) (n : ℕ) : Coeff (fun p : C => R p (n+1)) :=
  (jets C (n+1)).kernel fun p => (lower p n).toAddMonoidHom

theorem degree_test {V : Opens C} (b : (p : V) → R p.val (n+1)) :
    (degree C n).pred b ↔ (localPredicate (E := ℂ × ℂ) C (n+1)).pred (U := V) b ∧
    ∀ p : V,lower p.val n (b p) = 0 := Iff.rfl

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]

theorem lower_eq_zero (p : C) (a : R p (n+1)) :
    lower p n a = 0 ↔ ∃ t : Stalk p.val,
      t ∈ ideal C p.val ^ (n+1) ∧ Ideal.Quotient.mk _ t = a := by
  constructor
  · intro ha
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨t,Ideal.Quotient.eq_zero_iff_mem.mp ha,rfl⟩
  rintro ⟨t,ht,rfl⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ht

theorem square_zero {p : C} {a b : R p (n+1)}
    (ha : lower p n a = 0) (hb : lower p n b = 0) : a * b = 0 := by
  obtain ⟨s,hs,rfl⟩ := (lower_eq_zero p a).mp ha
  obtain ⟨t,ht,rfl⟩ := (lower_eq_zero p b).mp hb
  rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem]
  apply Ideal.pow_le_pow_right (show n+1+1 ≤ n+1+(n+1) by omega)
  rw [pow_add]
  exact Ideal.mul_mem_mul hs ht

theorem affine_product {p : C} {a b : R p (n+1)}
    (ha : lower p n a = 0) (hb : lower p n b = 0) :
    (1+a)*(1+b) = 1+(a+b) := by
  rw [add_mul,one_mul,mul_add,mul_one,square_zero ha hb]
  abel

theorem one_add_unit {p : C} {a : R p (n+1)} (ha : lower p n a = 0) :
    IsUnit (1+a) := by
  refine IsUnit.of_mul_eq_one (1 + -a) ?_
  rw [affine_product ha (by rw [map_neg,ha,neg_zero]),add_neg_cancel,add_zero]

end InfinitesimalLayer
end Line

end
end ANNS.ChapterIV.SmoothCurve
