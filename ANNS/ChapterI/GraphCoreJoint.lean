module

public import ANNS.ChapterI.GraphCoreAdjoint

/-! # I.8.63. The two differentials as one operator on a Hilbert direct sum. -/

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
variable {U L : Type*} [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (P : Pair V W H K) (Q : Pair V U H L) (hj : Q.j=P.j)

def joint : Pair V (W × U) H (WithLp 2 (K × L)) where
  j := P.j
  k := (prodContinuousLinearEquiv 2 ℂ K L).symm.toLinearEquiv.toLinearMap.comp (P.k.prodMap Q.k)
  a := P.a.prod Q.a
  b := P.b.coprod Q.b
  ibp x y := by
    rw [WithLp.prod_inner_apply]
    change ⟪P.k (P.a x),P.k y.1⟫_ℂ+⟪Q.k (Q.a x),Q.k y.2⟫_ℂ=
      ⟪P.j x,P.j (P.b y.1+Q.b y.2)⟫_ℂ
    rw [P.ibp,Q.ibp,hj,map_add,inner_add_right]

theorem joint_dense (hp : DenseRange P.k) (hq : DenseRange Q.k) :
    DenseRange (P.joint Q hj).k := by
  let e := (prodContinuousLinearEquiv 2 ℂ K L).symm
  exact e.surjective.denseRange.comp (hp.prodMap hq) e.continuous

theorem joint_weak {u : H} {v : WithLp 2 (K × L)} :
    (P.joint Q hj).Weak u v ↔ P.Weak u v.ofLp.1 ∧ Q.Weak u v.ofLp.2 := by
  have ht (x : W) (y : U) : ⟪(P.joint Q hj).k (x,y),v⟫_ℂ=
      ⟪P.k x,v.ofLp.1⟫_ℂ+⟪Q.k y,v.ofLp.2⟫_ℂ := WithLp.prod_inner_apply _ _
  have hs (x : W) (y : U) : ⟪(P.joint Q hj).j ((P.joint Q hj).b (x,y)),u⟫_ℂ=
      ⟪P.j (P.b x),u⟫_ℂ+⟪Q.j (Q.b y),u⟫_ℂ := by
    change ⟪P.j (P.b x+Q.b y),u⟫_ℂ=_
    rw [hj,map_add,inner_add_left]
  constructor
  · intro h
    constructor
    · intro x
      simpa only [ht,hs,map_zero,inner_zero_left,add_zero] using h (x,0)
    · intro y
      simpa only [ht,hs,map_zero,inner_zero_left,zero_add] using h (0,y)
  · rintro ⟨hp,hq⟩ ⟨x,y⟩
    rw [ht,hs,hp x,hq y]

def laplace (x : V) := P.b (P.a x)+Q.b (Q.a x)

include hj in
theorem swap_noDefect (h : NoDefect P.j (P.laplace Q)) : NoDefect Q.j (Q.laplace P) := by
  intro u hu
  apply h
  intro x
  have hh := hu x
  rw [hj,laplace,add_comm (Q.b _)] at hh
  exact hh
end Pair

end ANNS.GraphCore
