module

public import Oka.AnalyticJetLength
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Noetherian.Nilpotent

/-! Lifting coefficient fields in characteristic zero without a finite type hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CoefficientLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {K R S : Type} [Field K] [CharZero K] [CommRing R] [CommRing S]

/-- A characteristic-zero field is formally smooth over the rationals, with no finite
generation assumption. -/
theorem smooth (K : Type) [Field K] [CharZero K] : Algebra.FormallySmooth ℚ K := by
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis ℚ K
  let _ := h.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable h.1

/-- Lift a coefficient field through a nilpotent extension of rational algebras. -/
theorem lift (c : ℚ →+* R) (g : R →+* S) (hg : Function.Surjective g)
    (hn : IsNilpotent (RingHom.ker g)) (f : K →+* S) :
    ∃ t : K →+* R, ∀ x, g (t x) = f x := by
  let _ := c.toAlgebra
  let _ := (g.comp c).toAlgebra
  let _ := smooth K
  let p : R →ₐ[ℚ] S := { g with commutes' := fun _ => rfl }
  have e : f.comp (algebraMap ℚ K) = g.comp c := Subsingleton.elim _ _
  let h : K →ₐ[ℚ] S := { f with commutes' := fun x => DFunLike.congr_fun e x }
  exact ⟨(Algebra.FormallySmooth.liftOfSurjective h p hg hn).toRingHom,
    Algebra.FormallySmooth.liftOfSurjective_apply h p hg hn⟩
end Oka.Grauert.CoefficientLift
