module

public import Oka.NormalizeCompleteRegular

/-! A local reduced Noetherian ring integrally closed in its total quotient ring is a domain. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Polynomial
variable {R : Type} [CommRing R]

theorem local_idempotent [IsLocalRing R] {x : R} (h : x*x = x) : x = 0 ∨ x = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with e | e
  · exact Or.inr (e.mul_right_inj.mp (by rw [h,mul_one]))
  · exact Or.inl (e.mul_right_inj.mp (by rw [sub_mul,one_mul,h,sub_self,mul_zero]))

theorem integral_idempotent {S : Type} [CommRing S] (R : Type) [CommRing R] [Nontrivial R] [Algebra R S]
    {x : S} (h : x*x = x) : IsIntegral R x := by
  refine ⟨X^2-X, monic_X_pow_sub (by rw [degree_X]; norm_num), ?_⟩
  simp [sq,h]

local notation "K" => FractionRing R
local notation "ι" => algebraMap R (FractionRing R)

theorem fraction_idempotent [IsLocalRing R] [IsIntegrallyClosed R]
    {x : K} (h : x*x = x) : x = 0 ∨ x = 1 := by
  obtain ⟨y,rfl⟩ := (isIntegrallyClosed_iff K).mp inferInstance (integral_idempotent R h)
  rw [← map_mul] at h
  rcases local_idempotent (IsFractionRing.injective R K h) with e | e
  · exact Or.inl (by rw [e,map_zero])
  · exact Or.inr (by rw [e,map_one])

theorem orthogonal_local [IsLocalRing R] [IsIntegrallyClosed R] {x y : R}
    (h : x*y = 0) (hd : x+y ∈ nonZeroDivisors R) : x = 0 ∨ y = 0 := by
  let d : nonZeroDivisors R := ⟨x+y,hd⟩
  let z := IsLocalization.mk' K x d
  have e : z * ι (x+y) = ι x := IsLocalization.mk'_spec K x d
  have u : IsUnit (ι (x+y)) := IsLocalization.map_units K d
  have i : z*z = z := by
    apply u.mul_left_inj.mp
    apply u.mul_left_inj.mp
    rw [show z*z * ι (x+y) * ι (x+y) = z * ι (x+y) * (z * ι (x+y)) by ring,e,
      ← map_mul,← map_mul,mul_add,h,add_zero]
  rcases fraction_idempotent i with t | t
  · rw [t,zero_mul] at e
    exact Or.inl (IsFractionRing.injective R K (e.symm.trans (map_zero _).symm))
  rw [t,one_mul] at e
  exact Or.inr (add_left_cancel ((IsFractionRing.injective R K e).trans (add_zero x).symm))

theorem normal_domain (R : Type) [CommRing R] [IsReduced R] [IsNoetherianRing R]
    [IsLocalRing R] [IsIntegrallyClosed R] : IsDomain R := by
  have : NoZeroDivisors R := by
    constructor
    intro x z h
    obtain ⟨y,hy,hd⟩ := complete_regular x
    rcases orthogonal_local hy hd with e | e
    · exact Or.inl e
    rw [e,add_zero] at hd
    exact Or.inr (mem_nonZeroDivisors_iff_right.mp hd z ((mul_comm _ _).trans h))
  exact NoZeroDivisors.to_isDomain _
end Oka.Grauert.Normalize
