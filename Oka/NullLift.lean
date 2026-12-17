module

public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Extend a point with values in an algebraically closed field along an integral domain, keeping exactly the given kernel on the coefficient ring. -/

@[expose] public section
noncomputable section
namespace Oka.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open scoped Classical
open Polynomial
variable {A B K : Type} [CommRing A] [CommRing B] [Field K]

theorem faithful [IsDomain A] [IsDomain B] [Algebra A B] [Algebra A K]
    [Module.IsTorsionFree A K] [Algebra.IsAlgebraic A B] (j : B →ₐ[A] K) :
    Function.Injective j := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra h
  obtain ⟨p,hp,e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A) x).exists_coeff_ne_zero_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero h)
  have he := aeval_algHom_apply j x p
  rw [hx,e,map_zero,aeval_def,eval₂_at_zero] at he
  apply hp
  exact (Module.isTorsionFree_iff_algebraMap_injective.mp ‹Module.IsTorsionFree A K›)
    (he.trans (map_zero _).symm)

theorem extend [IsDomain B] [IsAlgClosed K] (a : A →+* B) (b : A →+* K)
    (h : ∀ x, a x = 0 ↔ b x = 0) (hi : Algebra.IsIntegral a.range B) :
    ∃ j : B →+* K, Function.Injective j ∧ ∀ x, j (a x) = b x := by
  let r := a.rangeRestrict
  have e (x : A) : r x = 0 ↔ b x = 0 :=
    (show r x = 0 ↔ a x = 0 from Subtype.ext_iff).trans (h x)
  let c := r.liftOfSurjective a.rangeRestrict_surjective
    ⟨b,fun x hx => (e x).mp hx⟩
  have t (x : A) : c (r x) = b x :=
    RingHom.liftOfSurjective_comp_apply _ _ _ _
  have ci : Function.Injective c := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := a.rangeRestrict_surjective x
    exact (e y).mpr ((t y).symm.trans hx)
  let _ := c.toAlgebra
  have : Module.IsTorsionFree a.range K := Module.isTorsionFree_iff_algebraMap_injective.mpr ci
  let j : B →ₐ[a.range] K := IsAlgClosed.lift
  exact ⟨j.toRingHom,faithful j,fun x => (j.commutes (r x)).trans (t x)⟩
end Oka.Nullstellensatz
