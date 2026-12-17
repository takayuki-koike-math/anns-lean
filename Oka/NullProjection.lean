module

public import Oka.NullFamily
public import Oka.NullIntegral

/-! Projection by a distinguished equation makes a quotient of the analytic local ring integral over the image of the smaller analytic local ring. -/

@[expose] public section
noncomputable section
namespace Oka.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open scoped Topology Classical ContDiff
open Set Filter Metric Polynomial HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable [FiniteDimensional ℂ V]
variable (I : Ideal (HolGerm (V × ℂ))) (P : (HolGerm V)[X])
variable (hm : P.Monic) (hc : P.map value = X ^ P.natDegree) (h : polynomial P ∈ I)

abbrev projection := (Ideal.Quotient.mk I).comp polynomial

include hm hc h

theorem reduce (a : HolGerm (V × ℂ)) :
    ∃ r : (HolGerm V)[X], ∃ q : HolGerm (V × ℂ),
      a = polynomial r + polynomial P * q ∧ Ideal.Quotient.mk I a = projection I r := by
  obtain ⟨r,_,q,e⟩ := distinguished_division P hm hc a
  refine ⟨r,q,e,?_⟩
  rw [e,map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr h,zero_mul,add_zero]
  rfl

theorem surjective : Function.Surjective (projection I) := by
  intro z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨r,_,_,e⟩ := reduce I P hm hc h a
  exact ⟨r,e.symm⟩

theorem integral : Algebra.IsIntegral ((projection I).comp C).range (HolGerm (V × ℂ) ⧸ I) :=
  integral_range (projection I) (surjective I P hm hc h) P hm (Ideal.Quotient.eq_zero_iff_mem.mpr h)
end Oka.Nullstellensatz
