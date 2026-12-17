module

public import Oka.Germ
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The fields of complex-valued functions modulo an ultrafilter. All instances here are local to the proofs. -/

@[expose] public section
noncomputable section
namespace Oka.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open scoped Topology Classical ContDiff
open Set Filter Metric Polynomial HolGerm
variable {ι : Type} (U : Ultrafilter ι)

theorem coe_zero {f : ι → ℂ} :
    Germ.coeRingHom (U : Filter ι) f = 0 ↔ ∀ᶠ x in (U : Filter ι), f x = 0 :=
  Germ.coe_eq (f := f) (g := 0)

theorem avoid {f : ι → ℂ} (h : Germ.coeRingHom (U : Filter ι) f ≠ 0) :
    ∀ᶠ x in (U : Filter ι), f x ≠ 0 :=
  (Ultrafilter.eventually_or.mp (Eventually.of_forall (fun x => Classical.em (f x = 0)) :
    ∀ᶠ x in (U : Filter ι), f x = 0 ∨ f x ≠ 0)).resolve_left (mt (coe_zero U).mpr h)

@[instance_reducible] def ultraField : Field (Germ (U : Filter ι) ℂ) :=
  Field.ofIsUnitOrEqZero (by
    intro x
    induction x using Germ.inductionOn with
    | h f =>
      by_cases e : Germ.coeRingHom (U : Filter ι) f = 0
      · exact Or.inr e
      apply Or.inl
      let b := Germ.coeRingHom (U : Filter ι) (fun x => (f x)⁻¹)
      suffices t : Germ.coeRingHom (U : Filter ι) f * b = 1 from
        ⟨⟨_,b,t,(mul_comm _ _).trans t⟩,rfl⟩
      change Germ.coeRingHom (U : Filter ι) (fun x => f x * (f x)⁻¹) = 1
      exact Germ.coe_eq.mpr ((avoid U e).mono fun x hx => mul_inv_cancel₀ hx))

theorem coe_surjective : Function.Surjective (Germ.coeRingHom (U : Filter ι) (R := ℂ)) :=
  fun x => Germ.inductionOn x (fun f => ⟨f,rfl⟩)
end Oka.Nullstellensatz
