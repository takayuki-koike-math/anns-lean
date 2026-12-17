module

public import Oka.NullProjection

/-! Realizing a prime containing a distinguished polynomial. Choose its last coordinate in an algebraically closed ultrapower and use analytic root control to prove convergence. -/

@[expose] public section
noncomputable section
namespace Oka.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open scoped Topology Classical ContDiff
open Set Filter Metric Polynomial HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable [FiniteDimensional ℂ V]
variable (I : Ideal (HolGerm (V × ℂ))) [I.IsPrime] (P : (HolGerm V)[X])
variable (hm : P.Monic) (hc : P.map value = X ^ P.natDegree) (h : polynomial P ∈ I)
include hm hc h

theorem distinguished (ind : All V) : Realized I := by
  let a := (projection I).comp C
  obtain ⟨ι,U,x,hx,e⟩ := ind (RingHom.ker a) (RingHom.ker_isPrime a)
  let _ := ultraField U
  have := ultraClosed U
  obtain ⟨j,hj,d⟩ := extend a (atFamily hx) e (integral I P hm hc h)
  let m := j.comp (projection I)
  obtain ⟨y,hy⟩ := coe_surjective U (m X)
  have E (Q : (HolGerm V)[X]) :
      Q.eval₂ (atFamily hx) (Germ.coeRingHom (U : Filter ι) y) = j (projection I Q) := by
    have g : m.comp C = atFamily hx := RingHom.ext d
    rw [hy,← g,← hom_eval₂,eval₂_C_X]
    rfl
  have root := E P
  have z : projection I P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [z,map_zero] at root
  have t := pair_tendsto hx y P hm hc root
  refine ⟨ι,U,fun i => (x i,y i),t,fun v => ?_⟩
  obtain ⟨r,q,hv,hr⟩ := reduce I P hm hc h v
  rw [← Ideal.Quotient.eq_zero_iff_mem,hr,← hj.eq_iff,map_zero,hv,map_add,map_mul,
    pair_poly hx y r t,pair_poly hx y P t,root,zero_mul,add_zero,E]
end Oka.Nullstellensatz
