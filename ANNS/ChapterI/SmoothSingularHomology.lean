module

public import ANNS.ChapterI.SmoothSingularCurrentPeriods

/-! # Integration on actual smooth singular homology

Boundaries give explicit current boundaries, so the integration class
descends to kernel/range homology without Hausdorff assumptions. Its
pairing is exactly the integral of the represented closed form.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothSingular

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

abbrev Cycles (p : ℕ) := (boundary (E := E) (M := M) (n := p)).ker

local instance instSmoothSingularHomologyAdd (p : ℕ) : AddCommGroup (Cycles (E := E) (M := M) p) :=
  (Cycles (E := E) (M := M) p).addCommGroup
local instance instSmoothSingularHomologyModule (p : ℕ) : Module ℂ (Cycles (E := E) (M := M) p) :=
  (Cycles (E := E) (M := M) p).module

def boundaryToCycles (p : ℕ) : Chain E M (p+2) →ₗ[ℂ] Cycles (E := E) (M := M) p :=
  (boundary (n := p+1)).codRestrict _ (fun s ↦ boundary_square s)

abbrev Homology (p : ℕ) := Cycles (E := E) (M := M) p ⧸ (boundaryToCycles (E := E) (M := M) p).range

abbrev ZeroHomology := Chain E M 0 ⧸ (boundary (E := E) (M := M) (n := 0)).range

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instSmoothSingularHomologyKerAdd (p : ℕ) :
    AddCommGroup (ManifoldExteriorDerivative.smoothDCLM (p := p) A).ker :=
  (ManifoldExteriorDerivative.smoothDCLM (p := p) A).ker.addCommGroup
local instance instSmoothSingularHomologyKerModule (p : ℕ) :
    Module ℂ (ManifoldExteriorDerivative.smoothDCLM (p := p) A).ker :=
  (ManifoldExteriorDerivative.smoothDCLM (p := p) A).ker.module

def integrationClassesLM (p q : ℕ) : Cycles (E := E) (M := M) p →ₗ[ℂ]
    ManifoldCompactCurrent.Cohomology A p q where
  toFun s := integrationClass A p q s.val s.property
  map_add' s t := by
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact (chainCurrent A).map_add s.val t.val
  map_smul' z s := by
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact (chainCurrent A).map_smul z s.val

theorem integration_boundary_zero (p q : ℕ) (b : Chain E M (p+2)) :
    integrationClassesLM A p q (boundaryToCycles p b)=0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  let s : ℂ := (-1)^(q+1)
  have hs : s ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  refine ⟨s⁻¹ • chainCurrent A b,?_⟩
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro η
  change s*(s⁻¹*chainCurrent A b (ManifoldExteriorDerivative.smoothDCLM A η))=chainCurrent A (boundary b) η
  rw [← mul_assoc,mul_inv_cancel₀ hs,one_mul,chain_stokes]

def homologyIntegration (p q : ℕ) : Homology (E := E) (M := M) p →ₗ[ℂ]
    ManifoldCompactCurrent.Cohomology A p q :=
  (boundaryToCycles (E := E) (M := M) p).range.liftQ (integrationClassesLM A p q) (by
    rintro _ ⟨b,rfl⟩
    exact integration_boundary_zero A p q b)

theorem homologyIntegration_mk (p q : ℕ) (s : Cycles (E := E) (M := M) p) :
    homologyIntegration A p q (Submodule.Quotient.mk s)=integrationClass A p q s.val s.property := rfl

def integerHomologyIntegration (n p : ℕ) : Homology (E := E) (M := M) p →ₗ[ℂ]
    ManifoldCompactCurrent.IntegerCohomology A n ((n : ℤ)-(p+1 : ℕ)) :=
  (ManifoldCompactCurrent.integerPositiveComparison A n p 0).symm.toLinearMap.comp (homologyIntegration A p 0)

theorem integerDuality_homologyIntegration (n p : ℕ)
    [T2Space (ManifoldDeRham.PositiveCohomology A (p+1))] (s : Cycles (E := E) (M := M) p) :
    ManifoldCompactCurrent.integerPositiveDuality A n p
      (integerHomologyIntegration A n p (Submodule.Quotient.mk s))=period A p s.val s.property :=
  integerDuality_integrationClass A n p s.val s.property

def zeroIntegrationClassesLM (q : ℕ) : Chain E M 0 →ₗ[ℂ] ManifoldCompactCurrent.ZeroCohomology A q where
  toFun := zeroIntegrationClass A q
  map_add' s t := by
    unfold zeroIntegrationClass
    rw [map_add]
    rfl
  map_smul' z s := by
    unfold zeroIntegrationClass
    rw [map_smul]
    rfl

theorem zeroIntegration_boundary_zero (q : ℕ) (b : Chain E M 1) :
    zeroIntegrationClassesLM A q (boundary b)=0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  let s : ℂ := (-1)^(q+1)
  have hs : s ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  refine ⟨s⁻¹ • chainCurrent A b,?_⟩
  apply ContinuousLinearMap.ext
  intro η
  change s*(s⁻¹*chainCurrent A b (ManifoldExteriorDerivative.smoothDCLM A η))=chainCurrent A (boundary b) η
  rw [← mul_assoc,mul_inv_cancel₀ hs,one_mul,chain_stokes]

def zeroHomologyIntegration (q : ℕ) : ZeroHomology (E := E) (M := M) →ₗ[ℂ]
    ManifoldCompactCurrent.ZeroCohomology A q :=
  (boundary (E := E) (M := M) (n := 0)).range.liftQ (zeroIntegrationClassesLM A q) (by
    rintro _ ⟨b,rfl⟩
    exact zeroIntegration_boundary_zero A q b)

end ANNS.SmoothSingular
