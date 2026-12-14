module

public import ANNS.ChapterI.FlatPrimalScalarDifferential
public import ANNS.ChapterI.NonnegativeCohomologyPi

/-! # All-degree scalar components of a simply-connected flat bundle

The original flat bundle need not be presented as trivial. The proved
parallel frame induces this equivalence on the original native quotient;
the component cycles are actual original scalar forms.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance scalarCohomologyPrimalGroup : ∀ p,AddCommGroup (Primal.Forms A p) := fun _ ↦ inferInstance
local instance scalarCohomologyPrimalModule : ∀ p,Module ℂ (Primal.Forms A p) := fun _ ↦ inferInstance
local instance scalarCohomologyScalarGroup : ∀ p,AddCommGroup (ManifoldDeRham.Space D p) := fun _ ↦ inferInstance
local instance scalarCohomologyScalarModule : ∀ p,Module ℂ (ManifoldDeRham.Space D p) := fun _ ↦ inferInstance

def scalarCohomologyComponentsEquiv (p : ℕ) : FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ]
    (Fin r → ManifoldDeRham.Cohomology D p) :=
  (NonnegativeCohomology.cohomologyEquiv (FlatPrimalDeRham.d c hc A) (FlatPrimalDeRham.d_square c hc A)
    (NonnegativeCohomology.piDifferential (Fin r) (ManifoldDeRham.d D))
    (NonnegativeCohomology.piDifferential_square (Fin r) (ManifoldDeRham.d D) (ManifoldDeRham.d_square D))
    (c.scalarComponentsEquiv hc A D) (c.scalarComponentsEquiv_d hc A D) p).trans
      (NonnegativeCohomology.piCohomologyEquiv (Fin r) (ManifoldDeRham.d D) (ManifoldDeRham.d_square D) p)

def scalarCycleComponent (p : ℕ) (α : FlatPrimalDeRham.cycles c hc A p) (i : Fin r) :
    ManifoldDeRham.cycles D p :=
  ⟨c.toScalarComponents hc A D α.val i,by
    have h := congrFun (c.scalarComponentsEquiv_d hc A D p α.val) i
    rw [α.property,map_zero] at h
    exact h.symm⟩

theorem scalarCohomologyComponentsEquiv_classOf (p : ℕ) (α : FlatPrimalDeRham.cycles c hc A p) (i : Fin r) :
    c.scalarCohomologyComponentsEquiv hc A D p (FlatPrimalDeRham.classOf c hc A p α) i=
      ManifoldDeRham.classOf D p (c.scalarCycleComponent hc A D p α i) := rfl

end ANNS.CousinData.Cocycle
