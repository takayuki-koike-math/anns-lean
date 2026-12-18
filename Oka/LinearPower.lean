module

public import Oka.LinearReduction

/-! The successive quotients of powers of an injective endomorphism all have the same dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LinearReduction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable (x y : A →ₗ[ℂ] A)


def step : Red x →ₗ[ℂ] Red (y.comp x) :=
  x.range.mapQ (y.comp x).range y (by
    rintro _ ⟨a,rfl⟩
    exact ⟨a,rfl⟩)

def forgetStep : Red (y.comp x) →ₗ[ℂ] Red y :=
  Submodule.factor (LinearMap.range_comp_le_range x y)

theorem step_exact (hi : Function.Injective y) :
    ShortLinear (step x y) (forgetStep x y) := by
  refine ⟨?_,?_,Submodule.factor_surjective (LinearMap.range_comp_le_range x y)⟩
  · rw [injective_iff_map_eq_zero]
    intro a
    obtain ⟨a,rfl⟩ := x.range.mkQ_surjective a
    change (y.comp x).range.mkQ (y a) = 0 → _
    intro h
    obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b,hi hb⟩
  intro a
  constructor
  · obtain ⟨a,rfl⟩ := (y.comp x).range.mkQ_surjective a
    change y.range.mkQ a = 0 → _
    intro h
    obtain ⟨b,rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    exact ⟨x.range.mkQ b,rfl⟩
  rintro ⟨b,rfl⟩
  obtain ⟨b,rfl⟩ := x.range.mkQ_surjective b
  change y.range.mkQ (y b) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b,rfl⟩

theorem product_dimension (hi : Function.Injective y)
    [FiniteDimensional ℂ (Red x)] [FiniteDimensional ℂ (Red y)] :
    FiniteDimensional ℂ (Red (y.comp x)) ∧
      Module.finrank ℂ (Red (y.comp x)) =
        Module.finrank ℂ (Red x) + Module.finrank ℂ (Red y) := by
  have h := step_exact x y hi
  have := Module.Finite.of_exact h.exact h.onto
  exact ⟨this,h.dimension⟩

theorem power_dimension (hi : Function.Injective x)
    [FiniteDimensional ℂ (Red x)] (n : ℕ) :
    FiniteDimensional ℂ (Red (x^n)) ∧
      Module.finrank ℂ (Red (x^n)) = n * Module.finrank ℂ (Red x) := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.zero_mul]
    have e : (1 : A →ₗ[ℂ] A).range = ⊤ :=
      LinearMap.range_eq_top.mpr Function.surjective_id
    unfold Red
    rw [e]
    exact ⟨inferInstance,Module.finrank_zero_iff.mpr inferInstance⟩
  | succ n ih =>
    have := ih.1
    rw [pow_succ',Nat.succ_mul,← ih.2]
    exact product_dimension (x^n) x hi

end Oka.Grauert.LinearReduction
