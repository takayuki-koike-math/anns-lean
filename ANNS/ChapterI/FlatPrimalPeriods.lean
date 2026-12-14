module

public import ANNS.ChapterI.FlatPrimalScalarCohomology
public import ANNS.ChapterI.SmoothSingularCoefficientPi
public import ANNS.ChapterI.SmoothSingularDeRhamComparison

/-! # Actual parallel-frame periods of nontrivial flat-bundle forms

The frame is the proved native flat frame on a simply-connected base.
Each component is the original integral of an actual scalar tangent form.
The actual connection differential agrees with the singular coboundary.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle
open scoped ContDiff Manifold Simplicial

namespace ANNS.FlatPrimalPeriods
open BundleConnection NonnegativeCohomology SmoothSingular

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance flatPeriodPrimalGroup : ∀ p,AddCommGroup (Primal.Forms A p) := fun _ ↦ inferInstance
local instance flatPeriodPrimalModule : ∀ p,Module ℂ (Primal.Forms A p) := fun _ ↦ inferInstance

def cochain (p : ℕ) : Primal.Forms A p →ₗ[ℂ] SimplicialCochains.Cochain (simplicial E M) (Fin r → ℂ) p where
  toFun α s i := periodCochain D p (c.toScalarComponents hc A D α i) s
  map_add' α β := by
    funext s i
    change periodCochain D p (c.scalarComponentsEquiv hc A D p (α+β) i) s=_
    rw [map_add,Pi.add_apply,map_add]
    rfl
  map_smul' z α := by
    funext s i
    change periodCochain D p (c.scalarComponentsEquiv hc A D p (z • α) i) s=_
    rw [map_smul,Pi.smul_apply,map_smul]
    rfl

theorem cochain_d (p : ℕ) (α : Primal.Forms A p) :
    cochain c hc A D (p+1) (FlatPrimalDeRham.d c hc A p α)=
      SimplicialCochains.differential (simplicial E M) (Fin r → ℂ) p (cochain c hc A D p α) := by
  funext s i
  change periodCochain D (p+1) (c.scalarComponentsEquiv hc A D (p+1) (FlatPrimalDeRham.d c hc A p α) i) s=_
  rw [c.scalarComponentsEquiv_d,periodCochain_d]
  simp only [SimplicialCochains.differential_apply,Finset.sum_apply,Pi.smul_apply]
  rfl

def smoothCohomology (p : ℕ) : FlatPrimalDeRham.Cohomology c hc A p →ₗ[ℂ]
    SimplicialCochains.Cohomology (simplicial E M) (Fin r → ℂ) p :=
  cohomologyMap (FlatPrimalDeRham.d c hc A) (FlatPrimalDeRham.d_square c hc A)
    (SimplicialCochains.differential (simplicial E M) (Fin r → ℂ))
    (SimplicialCochains.differential_square (simplicial E M) (Fin r → ℂ))
    (cochain c hc A D) (cochain_d c hc A D) p

theorem smoothCohomology_component (p : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A p) (i : Fin r) :
    SimplicialCochains.piCoefficientEquiv (simplicial E M) (Fin r) ℂ p (smoothCohomology c hc A D p x) i=
      periodCohomology D p (c.scalarCohomologyComponentsEquiv hc A D p x i) := by
  refine Quotient.inductionOn x ?_
  intro α
  rfl

variable [T2Space M] [SigmaCompactSpace M]

theorem smoothCohomology_bijective (p : ℕ) : Function.Bijective (smoothCohomology c hc A D p) := by
  let e := (c.scalarCohomologyComponentsEquiv hc A D p).trans
    ((LinearEquiv.piCongrRight (fun _ : Fin r ↦ deRhamSmoothPeriodEquiv D p)).trans
      (SimplicialCochains.piCoefficientEquiv (simplicial E M) (Fin r) ℂ p).symm)
  have he : smoothCohomology c hc A D p=e.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply (SimplicialCochains.piCoefficientEquiv (simplicial E M) (Fin r) ℂ p).injective
    change _=(SimplicialCochains.piCoefficientEquiv (simplicial E M) (Fin r) ℂ p)
      ((SimplicialCochains.piCoefficientEquiv (simplicial E M) (Fin r) ℂ p).symm
        ((LinearEquiv.piCongrRight (fun _ : Fin r ↦ deRhamSmoothPeriodEquiv D p))
          (c.scalarCohomologyComponentsEquiv hc A D p x)))
    rw [LinearEquiv.apply_symm_apply]
    funext i
    exact smoothCohomology_component c hc A D p x i
  rw [he]
  exact e.bijective

def ordinaryCohomology (p : ℕ) : FlatPrimalDeRham.Cohomology c hc A p →ₗ[ℂ]
    AlgebraicTopology.SingularCohomology M (Fin r → ℂ) p :=
  (ordinarySmoothPiEquiv E M (Fin r) p).symm.toLinearMap.comp (smoothCohomology c hc A D p)

theorem ordinaryCohomology_bijective (p : ℕ) : Function.Bijective (ordinaryCohomology c hc A D p) :=
  (ordinarySmoothPiEquiv E M (Fin r) p).symm.bijective.comp (smoothCohomology_bijective c hc A D p)

def ordinaryPeriodEquiv (p : ℕ) : FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology M (Fin r → ℂ) p :=
  LinearEquiv.ofBijective (ordinaryCohomology c hc A D p) (ordinaryCohomology_bijective c hc A D p)

theorem ordinaryPeriodEquiv_restriction (p : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A p) :
    ordinarySmoothPiEquiv E M (Fin r) p (ordinaryPeriodEquiv c hc A D p x)=
      smoothCohomology c hc A D p x :=
  (ordinarySmoothPiEquiv E M (Fin r) p).apply_symm_apply _

end ANNS.FlatPrimalPeriods
