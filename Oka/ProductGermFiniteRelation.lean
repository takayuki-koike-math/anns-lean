module

public import Oka.ProductGermRelations

/-! A scalar relation holding at every nearby point remains true after evaluation in any commutative target ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProductGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm Cartesian
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable (a : Atlas A) (b : Atlas B) {x : X} {y : Y}
variable {I J : Type} {f : X → ℂ} {g : Y → ℂ} {H : X × Y → ℂ}

variable {C : Type} [CommRing C] [Fintype I]
variable (α : baseStalk A x →+* C)
variable {s : I → baseStalk A x} {F : I → X → ℂ}

/-- Apply a ring homomorphism to a scalar relation of actual germs. -/
theorem scalar_relation (hs : ∀ i, Rep A (s i) (F i)) (d : I → ℂ)
    (h : ∀ᶠ z in 𝓝 x, ∑ i, F i z * d i = 0) :
    ∑ i, α (s i) * α (scalar a x (d i)) = 0 := by
  have e : ∑ i, s i * scalar a x (d i) = 0 :=
    ((rep_sum Finset.univ fun i _ => (hs i).mul (rep_const a (d i))).congr h).unique rep_zero
  simpa only [map_sum,map_mul,map_zero] using congrArg α e

/-- Choose a basis only for the complex span of the finitely many coefficients.
The target ring itself need not have finite dimension over the complex numbers. -/
theorem finite_relation (hs : ∀ i, Rep A (s i) (F i)) (w : I → C)
    (h : ∀ᶠ z in 𝓝 x, ∑ i, α (scalar a x (F i z)) * w i = 0) :
    ∑ i, α (s i) * w i = 0 := by
  let _ := (α.comp (scalar a x)).toAlgebra
  let V := Submodule.span ℂ (range w)
  let _ : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (finite_range w)
  let v (i : I) : V := ⟨w i,Submodule.subset_span (mem_range_self i)⟩
  let E := Module.finBasis ℂ V
  have hz : ∀ᶠ z in 𝓝 x, ∑ i, F i z • v i = 0 := by
    filter_upwards [h] with z he
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact he
  have l (j : Fin (Module.finrank ℂ V)) :
      ∑ i, α (s i) * α (scalar a x (E.equivFun (v i) j)) = 0 := by
    apply scalar_relation a α hs
    filter_upwards [hz] with z he
    have t := congrArg (fun p : V => E.equivFun p j) he
    simpa only [map_sum,map_smul,map_zero,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,
      smul_eq_mul] using t
  have e (i : I) :
      w i = ∑ j, α (scalar a x (E.equivFun (v i) j)) * (E j).val := by
    have t := congrArg Subtype.val (E.sum_equivFun (v i)).symm
    rw [Submodule.coe_sum] at t
    exact t
  simp_rw [e,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,l,zero_mul,Finset.sum_const_zero]
end Oka.Grauert.ProductGerm
