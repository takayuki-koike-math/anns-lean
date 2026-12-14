module

public import ANNS.ChapterI.AssociatedGradedAlgebra

/-! # The associated graded module as an actual module over the associated graded ring -/

@[expose] public noncomputable section

namespace ANNS.AssociatedGraded

open scoped DirectSum

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- `I^n M / I^(n+1) M`, equipped with its standard quotient-module structure. -/
abbrev ModulePiece (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :=
  ↥(I ^ n • (⊤ : Submodule R M)) ⧸
    (I • ⊤ : Submodule R ↥(I ^ n • (⊤ : Submodule R M)))

theorem modulePiece_relation (I : Ideal R) (n : ℕ)
    (x : ↥(I ^ n • (⊤ : Submodule R M))) :
    x ∈ (I • ⊤ : Submodule R ↥(I ^ n • (⊤ : Submodule R M))) ↔
      (x : M) ∈ I ^ (n + 1) • (⊤ : Submodule R M) := by
  simp [Submodule.mem_smul_top_iff, pow_succ', mul_smul]

/-- The scalar-compatible homogeneous insertion into the Rees module. -/
def moduleHomogeneousLinear (I : Ideal R) (n : ℕ) :
    ↥(I ^ n • (⊤ : Submodule R M)) →ₗ[R] ANNS.Rees.module I M where
  toFun := ANNS.Rees.moduleHomogeneous I n
  map_add' x y := Subtype.ext (PolynomialModule.single_add n x.val y.val)
  map_smul' r x := Subtype.ext (PolynomialModule.single_smul n r x.val)

/-- Exactly the next-power coefficients are killed by `I` times the Rees module. -/
theorem module_relation (I : Ideal R) (p : ANNS.Rees.module I M) :
    p ∈ (I • ⊤ : Submodule R (ANNS.Rees.module I M)) ↔
      ∀ n, p.val.coeff n ∈ I ^ (n + 1) • (⊤ : Submodule R M) := by
  constructor
  · intro hp n
    induction hp using Submodule.smul_induction_on' with
    | smul r hr q _ =>
      change r • q.val.coeff n ∈ _
      rw [pow_succ', mul_smul]
      exact Submodule.smul_mem_smul hr (q.property n)
    | add p hp q hq ihp ihq => exact Submodule.add_mem _ ihp ihq
  · intro hp
    rw [ANNS.Rees.module_decomposition I p]
    apply Submodule.sum_mem
    intro n _
    have h : (⟨p.val.coeff n, p.property n⟩ : ↥(I ^ n • (⊤ : Submodule R M))) ∈
        (I • ⊤ : Submodule R ↥(I ^ n • (⊤ : Submodule R M))) :=
      (modulePiece_relation I n _).mpr (hp n)
    have hm := Submodule.mem_map_of_mem (f := moduleHomogeneousLinear (M := M) I n) h
    rw [Submodule.map_smul''] at hm
    have hle : I • Submodule.map (moduleHomogeneousLinear (M := M) I n) ⊤ ≤
        (I • ⊤ : Submodule R (ANNS.Rees.module I M)) := smul_le_smul_left I le_top
    exact hle hm

/-- Pin the coefficient ring explicitly: this avoids inference through the
polynomial-ring and submodule instance projections at the quotient boundary. -/
instance reesModuleHasQuotient (I : Ideal R) :
    HasQuotient (ANNS.Rees.module I M)
      (Submodule (reesAlgebra I) (ANNS.Rees.module I M)) :=
  @Submodule.hasQuotient (reesAlgebra I) (ANNS.Rees.module I M)
    inferInstance inferInstance inferInstance

/-- The associated graded module, with the action of `gr_I(R)` supplied by mathlib. -/
abbrev gradedModule (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :=
  ↥(ANNS.Rees.module I M) ⧸
    ((I.map (algebraMap R (reesAlgebra I))) •
      (⊤ : Submodule (reesAlgebra I) (ANNS.Rees.module I M)))

/-- The quotient-ring action is exported explicitly for downstream type inference. -/
instance gradedModuleModule (I : Ideal R) :
    Module (ANNS.Rees.gradedQuotient I) (gradedModule I M) := inferInstance

/-- The action is exposed directly to keep concrete ideal examples inexpensive to elaborate. -/
instance gradedModuleSMul (I : Ideal R) :
    SMul (ANNS.Rees.gradedQuotient I) (gradedModule I M) :=
  (gradedModuleModule (M := M) I).toSMul

/-- The finite family of coefficient classes of a Rees module element. -/
def moduleCoefficients (I : Ideal R) :
    ANNS.Rees.module I M →ₗ[R] ⨁ n, ModulePiece I M n where
  toFun p :=
    ⟨fun n => Submodule.Quotient.mk ⟨p.val.coeff n, p.property n⟩,
      Trunc.mk ⟨p.val.coeff.support.val, fun n => by
        by_cases h : n ∈ p.val.coeff.support
        · exact Or.inl h
        · right
          have he : (⟨p.val.coeff n, p.property n⟩ : ↥(I ^ n • (⊤ : Submodule R M))) = 0 :=
            Subtype.ext (Finsupp.notMem_support_iff.mp h)
          rw [he, Submodule.Quotient.mk_zero]⟩⟩
  map_add' p q := by
    ext n
    exact congrArg Submodule.Quotient.mk (show
      (⟨(p + q).val.coeff n, (p + q).property n⟩ : ↥(I ^ n • (⊤ : Submodule R M))) =
        ⟨p.val.coeff n, p.property n⟩ + ⟨q.val.coeff n, q.property n⟩ from rfl)
  map_smul' r p := by
    ext n
    exact congrArg Submodule.Quotient.mk (show
      (⟨(r • p).val.coeff n, (r • p).property n⟩ : ↥(I ^ n • (⊤ : Submodule R M))) =
        r • ⟨p.val.coeff n, p.property n⟩ from rfl)

theorem moduleCoefficients_apply (I : Ideal R) (p : ANNS.Rees.module I M) (n : ℕ) :
    moduleCoefficients I p n = Submodule.Quotient.mk ⟨p.val.coeff n, p.property n⟩ := rfl

theorem moduleCoefficients_homogeneous (I : Ideal R) (n : ℕ)
    (x : ↥(I ^ n • (⊤ : Submodule R M))) :
    moduleCoefficients I (ANNS.Rees.moduleHomogeneous I n x) =
      DirectSum.of (ModulePiece I M) n (Submodule.Quotient.mk x) := by
  ext j
  by_cases h : n = j
  · subst j
    simp [moduleCoefficients_apply, ANNS.Rees.moduleHomogeneous]
  · rw [DirectSum.of_eq_of_ne n j _ (Ne.symm h), moduleCoefficients_apply]
    have he : (⟨(ANNS.Rees.moduleHomogeneous I n x).val.coeff j,
        (ANNS.Rees.moduleHomogeneous I n x).property j⟩ :
        ↥(I ^ j • (⊤ : Submodule R M))) = 0 := by
      apply Subtype.ext
      simp [ANNS.Rees.moduleHomogeneous, h]
    rw [he, Submodule.Quotient.mk_zero]

theorem moduleCoefficients_surjective (I : Ideal R) :
    Function.Surjective (moduleCoefficients (M := M) I) := by
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, map_add _ _ _⟩
  | of n x =>
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨ANNS.Rees.moduleHomogeneous I n x, moduleCoefficients_homogeneous I n x⟩

theorem moduleCoefficients_ker (I : Ideal R) :
    (moduleCoefficients (M := M) I).ker =
      ((I.map (algebraMap R (reesAlgebra I))) •
        (⊤ : Submodule (reesAlgebra I) (ANNS.Rees.module I M))).restrictScalars R := by
  rw [Submodule.restrictScalars_map_smul_eq, Submodule.restrictScalars_top]
  ext p
  rw [LinearMap.mem_ker, DFinsupp.ext_iff, module_relation]
  simp only [moduleCoefficients_apply, DFinsupp.zero_apply, Submodule.Quotient.mk_eq_zero,
    modulePiece_relation]

/-- The actual `gr_I(R)`-module is the direct sum of the successive quotients in ANNS. -/
def moduleEquivDirectSum (I : Ideal R) : gradedModule I M ≃ₗ[R] ⨁ n, ModulePiece I M n := by
  let N := (I.map (algebraMap R (reesAlgebra I))) •
    (⊤ : Submodule (reesAlgebra I) (ANNS.Rees.module I M))
  let e₁ := (Submodule.Quotient.restrictScalarsEquiv
    (R := reesAlgebra I) (M := ANNS.Rees.module I M) R N).symm
  let e₂ := Submodule.quotEquivOfEq (R := R) (M := ANNS.Rees.module I M)
    (N.restrictScalars R) (moduleCoefficients (M := M) I).ker
    (moduleCoefficients_ker (M := M) I).symm
  let e₃ := LinearMap.quotKerEquivOfSurjective (R := R)
    (M := ANNS.Rees.module I M) (M₂ := DirectSum ℕ (ModulePiece I M))
    (moduleCoefficients I) (moduleCoefficients_surjective I)
  exact e₁.trans (e₂.trans e₃)

theorem moduleEquivDirectSum_mk (I : Ideal R) (p : ANNS.Rees.module I M) :
    moduleEquivDirectSum I (Submodule.Quotient.mk p) = moduleCoefficients I p := rfl

/-- ANNS I.5.13: finite modules have finite associated graded modules. -/
theorem module_finite [IsNoetherianRing R] [Module.Finite R M] (I : Ideal R) :
    Module.Finite (ANNS.Rees.gradedQuotient I) (gradedModule I M) := by
  have : Module.Finite (reesAlgebra I) (ANNS.Rees.module I M) :=
    ANNS.ChapterI.example_5_12_module I
  have : Module.Finite (reesAlgebra I) (gradedModule I M) := inferInstance
  exact Module.Finite.of_restrictScalars_finite (reesAlgebra I) _ _

end ANNS.AssociatedGraded
