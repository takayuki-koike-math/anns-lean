module

public import ANNS.ChapterI.LocalFlatGaugeScalarDifferential
public import ANNS.ChapterI.NativeOpenFlatCohomology
public import ANNS.ChapterI.NonnegativeCohomologyPi

/-! # Actual open flat cohomology in a local parallel frame

The equivalence acts on the genuine kernel/image quotient. The displayed
representative formula records the original component forms, not an
independent replacement complex.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle.LocalFlatGauge
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] {c : Cocycle ι M G} {U : Opens M}
    (g : LocalFlatGauge c U) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ)
      ((NativeIdentityCanonical.cocycle M 1).NativeFiber (F := Fin 1 → ℂ) (NativeIdentityCanonical.flat M 1)))

local instance : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance : ∀ p,AddCommGroup (Primal.Open.Space D U p) := fun _ ↦ inferInstance
local instance : ∀ p,Module ℂ (Primal.Open.Space D U p) := fun _ ↦ inferInstance

def scalarCohomologyComponentsEquiv (p : ℕ) : NativeOpenFlat.Cohomology c hc A U p ≃ₗ[ℂ]
    (Fin r → NativeOpenFlat.Cohomology (NativeIdentityCanonical.cocycle M 1)
      (NativeIdentityCanonical.flat M 1) D U p) :=
  (NonnegativeCohomology.cohomologyEquiv (NativeOpenFlat.d c hc A U) (NativeOpenFlat.d_square c hc A U)
    (NonnegativeCohomology.piDifferential (Fin r)
      (NativeOpenFlat.d (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) D U))
    (NonnegativeCohomology.piDifferential_square (Fin r)
      (NativeOpenFlat.d (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) D U)
      (NativeOpenFlat.d_square (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) D U))
    (g.scalarComponentsEquiv hc A D) (g.scalarComponentsEquiv_d hc A D) p).trans
      (NonnegativeCohomology.piCohomologyEquiv (Fin r)
        (NativeOpenFlat.d (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) D U)
        (NativeOpenFlat.d_square (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) D U) p)

def scalarCycleComponent (p : ℕ) (α : NonnegativeCohomology.cycles (NativeOpenFlat.d c hc A U) p) (i : Fin r) :
    NonnegativeCohomology.cycles
      (NativeOpenFlat.d (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) D U) p :=
  ⟨g.toScalarComponents hc A D α.val i,by
    have h := congrFun (g.scalarComponentsEquiv_d hc A D p α.val) i
    rw [α.property,map_zero] at h
    exact h.symm⟩

theorem scalarCohomologyComponentsEquiv_classOf (p : ℕ)
    (α : NonnegativeCohomology.cycles (NativeOpenFlat.d c hc A U) p) (i : Fin r) :
    g.scalarCohomologyComponentsEquiv hc A D p
      (NonnegativeCohomology.classOf (NativeOpenFlat.d c hc A U) (NativeOpenFlat.d_square c hc A U) p α) i=
        NonnegativeCohomology.classOf
          (NativeOpenFlat.d (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) D U)
          (NativeOpenFlat.d_square (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) D U)
          p (g.scalarCycleComponent hc A D p α i) := rfl

end ANNS.CousinData.Cocycle.LocalFlatGauge
