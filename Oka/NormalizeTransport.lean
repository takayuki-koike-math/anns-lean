module

public import Oka.Normalization

/-! Transport of integral closure in the total quotient ring along any ring isomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Third
variable {R S : Type} [CommRing R] [CommRing S]
variable (e : R ≃+* S)

/-- The algebraic normalization in the total quotient ring. -/
abbrev Closure (R : Type) [CommRing R] :=
  ↥(integralClosure R (FractionRing R))

abbrev fractions : FractionRing R ≃+* FractionRing S :=
  IsFractionRing.ringEquivOfRingEquiv e

theorem fractions_scalar (r : R) :
    fractions e (algebraMap R (FractionRing R) r) = algebraMap S (FractionRing S) (e r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap e r

theorem integral_fractions (z : FractionRing R) :
    IsIntegral R z ↔ IsIntegral S (fractions e z) := by
  constructor
  · exact IsIntegral.map_of_comp_eq e.toRingHom (fractions e).toRingHom
      (RingHom.ext fun r => (fractions_scalar e r).symm)
  intro h
  have t := IsIntegral.map_of_comp_eq e.symm.toRingHom (fractions e).symm.toRingHom
    (by
      apply RingHom.ext
      intro s
      apply (fractions e).injective
      exact (fractions_scalar e (e.symm s)).trans
        ((congrArg (algebraMap S (FractionRing S)) (e.apply_symm_apply s)).trans
          ((fractions e).apply_symm_apply _).symm)) h
  exact (fractions e).symm_apply_apply z ▸ t

def closureEquiv : Closure R ≃+* Closure S :=
  (fractions e).restrict (integralClosure R (FractionRing R))
    (integralClosure S (FractionRing S)) (integral_fractions e)

theorem closureEquiv_scalar (r : R) :
    closureEquiv e (algebraMap R (Closure R) r) = algebraMap S (Closure S) (e r) :=
  Subtype.ext (fractions_scalar e r)
end Oka.Grauert.Normalize
