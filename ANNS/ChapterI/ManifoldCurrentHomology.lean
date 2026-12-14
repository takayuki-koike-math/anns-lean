module

public import ANNS.ChapterI.ManifoldZeroCurrentDuality

/-! # Smooth-chain homology maps to the actual compact-current quotient

Stokes sends a boundary chain to a signed current boundary, with an
explicit inverse-sign primitive. Thus integration descends before any
Hausdorff hypothesis is used. Its pairing is the existing homology period.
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

namespace ANNS.ManifoldCompactCurrent
open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instManifoldCurrentHomology1 (p : ℕ) : AddCommGroup (ManifoldDeRham.positiveCycles (E := E) (M := M) p) :=
  (ManifoldDeRham.positiveCycles (E := E) (M := M) p).addCommGroup
local instance instManifoldCurrentHomology2 (p : ℕ) : Module ℂ (ManifoldDeRham.positiveCycles (E := E) (M := M) p) :=
  (ManifoldDeRham.positiveCycles (E := E) (M := M) p).module
local instance instManifoldCurrentHomology3 (p : ℕ) : AddCommGroup (smoothDCLM (p := p) A).ker :=
  (smoothDCLM (p := p) A).ker.addCommGroup
local instance instManifoldCurrentHomology4 (p : ℕ) : Module ℂ (smoothDCLM (p := p) A).ker :=
  (smoothDCLM (p := p) A).ker.module
local instance instManifoldCurrentHomology5 (p q : ℕ) : AddCommGroup (Cohomology A p q) := Submodule.Quotient.addCommGroup _
local instance instManifoldCurrentHomology6 (p q : ℕ) : Module ℂ (Cohomology A p q) := Submodule.Quotient.module _
local instance instManifoldCurrentHomology7 (q : ℕ) : AddCommGroup (ZeroCohomology A q) := Submodule.Quotient.addCommGroup _
local instance instManifoldCurrentHomology8 (q : ℕ) : Module ℂ (ZeroCohomology A q) := Submodule.Quotient.module _

def integrationCyclesLM (p q : ℕ) : ManifoldDeRham.positiveCycles (E := E) (M := M) p →ₗ[ℂ] cycles A p q where
  toFun s := integrationCycle A p q s.val s.property
  map_add' s t := Subtype.ext ((chainCurrent A).map_add s.val t.val)
  map_smul' z s := Subtype.ext ((chainCurrent A).map_smul z s.val)

def integrationClassesLM (p q : ℕ) :
    ManifoldDeRham.positiveCycles (E := E) (M := M) p →ₗ[ℂ] Cohomology A p q where
  toFun s := integrationClass A p q s.val s.property
  map_add' s t := by
    unfold integrationClass
    have he := (integrationCyclesLM A p q).map_add s t
    change integrationCycle A p q (s+t).val (s+t).property=
      integrationCycle A p q s.val s.property+integrationCycle A p q t.val t.property at he
    rw [he]
    rfl
  map_smul' z s := by
    unfold integrationClass
    have he := (integrationCyclesLM A p q).map_smul z s
    change integrationCycle A p q (z • s).val (z • s).property=
      z • integrationCycle A p q s.val s.property at he
    rw [he]
    rfl

theorem integration_boundary_eq_zero (p q : ℕ) (b : NearSimplex E M (p+2) →₀ ℂ) :
    integrationClassesLM A p q (ManifoldDeRham.positiveBoundary p b)=0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  let s : ℂ := (-1)^(q+1)
  have hs : s ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  refine ⟨s⁻¹ • chainCurrent A b,?_⟩
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro η
  change s*(s⁻¹*chainCurrent A b (smoothDCLM A η))=chainCurrent A (chainBoundary b) η
  rw [← mul_assoc,mul_inv_cancel₀ hs,one_mul,chain_stokes]

def homologyIntegration (p q : ℕ) : ManifoldDeRham.PositiveHomology (E := E) (M := M) p →ₗ[ℂ]
    Cohomology A p q :=
  (ManifoldDeRham.positiveBoundary (E := E) (M := M) p).range.liftQ
    (integrationClassesLM A p q) (by
      rintro _ ⟨b,rfl⟩
      exact integration_boundary_eq_zero A p q b)

theorem homologyIntegration_mk (p q : ℕ) (s : ManifoldDeRham.positiveCycles (E := E) (M := M) p) :
    homologyIntegration A p q (Submodule.Quotient.mk s)=integrationClass A p q s.val s.property := rfl

theorem pairing_homologyIntegration (p q : ℕ) (z : ManifoldDeRham.PositiveHomology (E := E) (M := M) p) :
    pairing A p q (homologyIntegration A p q z)=ManifoldDeRham.homologyPeriod A p z := by
  obtain ⟨s,rfl⟩ := (ManifoldDeRham.positiveBoundary (E := E) (M := M) p).range.mkQ_surjective z
  exact pairing_integrationClass A p q s.val s.property

def zeroIntegrationClassesLM (q : ℕ) : (NearSimplex E M 0 →₀ ℂ) →ₗ[ℂ] ZeroCohomology A q where
  toFun := zeroIntegrationClass A q
  map_add' s t := by
    unfold zeroIntegrationClass
    rw [map_add]
    rfl
  map_smul' z s := by
    unfold zeroIntegrationClass
    rw [map_smul]
    rfl

theorem zeroIntegration_boundary_eq_zero (q : ℕ) (b : NearSimplex E M 1 →₀ ℂ) :
    zeroIntegrationClassesLM A q (chainBoundary b)=0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  let s : ℂ := (-1)^(q+1)
  have hs : s ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  refine ⟨s⁻¹ • chainCurrent A b,?_⟩
  apply ContinuousLinearMap.ext
  intro η
  change s*(s⁻¹*chainCurrent A b (smoothDCLM A η))=chainCurrent A (chainBoundary b) η
  rw [← mul_assoc,mul_inv_cancel₀ hs,one_mul,chain_stokes]

def zeroHomologyIntegration (q : ℕ) : ManifoldDeRham.ZeroHomology (E := E) (M := M) →ₗ[ℂ]
    ZeroCohomology A q :=
  (chainBoundary (E := E) (M := M) (n := 0)).range.liftQ (zeroIntegrationClassesLM A q) (by
    rintro _ ⟨b,rfl⟩
    exact zeroIntegration_boundary_eq_zero A q b)

theorem zeroPairing_homologyIntegration (q : ℕ) (z : ManifoldDeRham.ZeroHomology (E := E) (M := M)) :
    zeroPairing A q (zeroHomologyIntegration A q z)=ManifoldDeRham.homologyPeriodZero A z := by
  obtain ⟨s,rfl⟩ := (chainBoundary (E := E) (M := M) (n := 0)).range.mkQ_surjective z
  rfl

end ANNS.ManifoldCompactCurrent
