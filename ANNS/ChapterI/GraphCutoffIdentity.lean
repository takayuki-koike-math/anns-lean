module

public import ANNS.ChapterI.GraphCoreTheorem

/-! # I.8.63. Localization on a test graph with the exact commutator error. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.GraphCore

open Filter Topology WithLp
open scoped InnerProductSpace ComplexConjugate
variable {V W H K : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
namespace Pair
variable (P : Pair V W H K)

/-- Multiplication by a real cutoff in the two consecutive degrees.
The last equation says that the first order commutator commutes with
the cutoff. No derivative estimate is included. -/
structure Cutoff where
  m : V →ₗ[ℂ] V
  n : W →ₗ[ℂ] W
  left : ∀ x y,⟪P.j (m x),P.j y⟫_ℂ=⟪P.j x,P.j (m y)⟫_ℂ
  right : ∀ x y,⟪P.k (n x),P.k y⟫_ℂ=⟪P.k x,P.k (n y)⟫_ℂ
  first : ∀ x,P.a (m (m x))-n (P.a (m x))=n (P.a (m x)-n (P.a x))

namespace Cutoff
variable {P} (χ : Cutoff P)
def error (x : V) := P.k (P.a (χ.m x)-χ.n (P.a x))

theorem localization (x : V) :
    (⟪P.j (P.b (P.a (χ.m (χ.m x)))),P.j x⟫_ℂ).re=
      ‖P.k (P.a (χ.m x))‖^2-‖χ.error x‖^2 := by
  have hi : ⟪P.j (P.b (P.a (χ.m (χ.m x)))),P.j x⟫_ℂ=
      ⟪P.k (P.a (χ.m (χ.m x))),P.k (P.a x)⟫_ℂ := P.dual.ibp _ _
  have he : P.k (χ.n (P.a x))=P.k (P.a (χ.m x))-χ.error x := by
    rw [error,map_sub,sub_sub_cancel]
  rw [hi,sub_eq_iff_eq_add.mp (χ.first x),map_add,inner_add_left,χ.right,χ.right,he]
  change (⟪χ.error x,P.k (P.a (χ.m x))-χ.error x⟫_ℂ+
    ⟪P.k (P.a (χ.m x)),P.k (P.a (χ.m x))-χ.error x⟫_ℂ).re=_
  rw [inner_sub_right,inner_sub_right,← inner_conj_symm (P.k (P.a (χ.m x))) (χ.error x)]
  simp only [Complex.add_re,Complex.sub_re,Complex.conj_re,inner_self_eq_norm_sq_to_K]
  simp [pow_two]

theorem bound (x : V)
    (h : ⟪P.j (χ.m (χ.m x))+P.j (P.b (P.a (χ.m (χ.m x)))),P.j x⟫_ℂ=0) :
    ‖P.j (χ.m x)‖ ≤ ‖χ.error x‖ := by
  rw [inner_add_left,χ.left,inner_self_eq_norm_sq_to_K] at h
  have hh := congrArg Complex.re h
  rw [Complex.add_re,χ.localization,Complex.zero_re] at hh
  simp only [pow_two,RCLike.ofReal_eq_complex_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at hh
  nlinarith [sq_nonneg ‖P.k (P.a (χ.m x))‖,norm_nonneg (χ.error x)]
end Cutoff
end Pair

end ANNS.GraphCore
