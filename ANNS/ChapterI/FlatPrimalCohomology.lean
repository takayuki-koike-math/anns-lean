module

public import ANNS.ChapterI.FlatPrimalDifferential
public import ANNS.ChapterI.FlatPrimalDeRham
public import ANNS.ChapterI.ContractibleOpenDeRham

/-! # Actual full-chart comparison and Poincaré lemma for flat coefficients

The quotient comparison is induced by the proved cochain equivalence of
native primal forms, not by an assumed equivalence of their cohomology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle
open scoped Manifold ContDiff

namespace ANNS.CousinData.Cocycle
open ChartScalarReconstruction BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (a : OpenPartialHomeomorph M E) (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hs : a.source=univ)

def flatPrimalCyclesEquiv (p : ℕ) : FlatPrimalDeRham.cycles c hc A p ≃ₗ[ℂ]
    OpenDeRham.cycles (F := Fin r → ℂ) (targetOpen a) p where
  toFun η := ⟨c.flatPrimalOpenEquiv hc A a ha hs η.val,by
    change OpenEuclideanForms.d (targetOpen a) (c.flatPrimalOpenEquiv hc A a ha hs η.val)=0
    rw [← c.flatPrimalOpenEquiv_d,show smoothD A (c.nativePrimalConnection hc A) η.val=0 from η.property,map_zero]⟩
  invFun η := ⟨(c.flatPrimalOpenEquiv hc A a ha hs).symm η.val,by
    change smoothD A (c.nativePrimalConnection hc A) ((c.flatPrimalOpenEquiv hc A a ha hs).symm η.val)=0
    rw [← c.flatPrimalOpenEquiv_symm_d,show OpenEuclideanForms.d (targetOpen a) η.val=0 from η.property,map_zero]⟩
  left_inv η := Subtype.ext ((c.flatPrimalOpenEquiv hc A a ha hs).symm_apply_apply η.val)
  right_inv η := Subtype.ext ((c.flatPrimalOpenEquiv hc A a ha hs).apply_symm_apply η.val)
  map_add' η ζ := Subtype.ext ((c.flatPrimalOpenEquiv hc A a ha hs).map_add _ _)
  map_smul' z η := Subtype.ext ((c.flatPrimalOpenEquiv hc A a ha hs).map_smul _ _)

theorem flatPrimalCyclesEquiv_boundaries (p : ℕ) :
    (FlatPrimalDeRham.boundaries c hc A p).map (c.flatPrimalCyclesEquiv hc A a ha hs p).toLinearMap=
      OpenDeRham.boundaries (F := Fin r → ℂ) (targetOpen a) p := by
  cases p with
  | zero => exact Submodule.map_bot _
  | succ p =>
    apply le_antisymm
    · rintro _ ⟨η,hη,rfl⟩
      obtain ⟨f,rfl⟩ := hη
      refine ⟨c.flatPrimalOpenEquiv hc A a ha hs f,?_⟩
      apply Subtype.ext
      exact (c.flatPrimalOpenEquiv_d hc A a ha hs f).symm
    · rintro _ ⟨η,rfl⟩
      refine ⟨FlatPrimalDeRham.boundary c hc A p ((c.flatPrimalOpenEquiv hc A a ha hs).symm η),⟨_,rfl⟩,?_⟩
      apply Subtype.ext
      change c.flatPrimalOpenEquiv hc A a ha hs
        (smoothD A (c.nativePrimalConnection hc A) ((c.flatPrimalOpenEquiv hc A a ha hs).symm η))=
          OpenEuclideanForms.d (targetOpen a) η
      rw [c.flatPrimalOpenEquiv_d,LinearEquiv.apply_symm_apply]

def flatPrimalCohomologyEquiv (p : ℕ) : FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ]
    OpenDeRham.Cohomology (F := Fin r → ℂ) (targetOpen a) p :=
  Submodule.Quotient.equiv _ _ (c.flatPrimalCyclesEquiv hc A a ha hs p)
    (c.flatPrimalCyclesEquiv_boundaries hc A a ha hs p)

theorem flatPrimalCohomologyEquiv_classOf (p : ℕ) (η : FlatPrimalDeRham.cycles c hc A p) :
    c.flatPrimalCohomologyEquiv hc A a ha hs p (FlatPrimalDeRham.classOf c hc A p η)=
      OpenDeRham.classOf (targetOpen a) p (c.flatPrimalCyclesEquiv hc A a ha hs p η) := rfl

def flatPrimalZeroEquiv (hconn : IsPreconnected a.target) (b : E) (hb : b ∈ a.target) :
    FlatPrimalDeRham.Cohomology c hc A 0 ≃ₗ[ℂ] (Fin r → ℂ) :=
  (c.flatPrimalCohomologyEquiv hc A a ha hs 0).trans
    ((OpenDeRham.zeroEquiv (targetOpen a)).trans (OpenEuclideanForms.zeroEquiv (targetOpen a) hconn b hb))

variable [hcontract : ContractibleSpace (targetOpen a)]

include ha hs hcontract in
theorem flatPrimal_contractible_primitive {p : ℕ} (η : Forms A (p+1))
    (hη : FlatPrimalDeRham.d c hc A (p+1) η=0) :
    ∃ β : Forms A p,FlatPrimalDeRham.d c hc A p β=η := by
  have hclosed : OpenEuclideanForms.d (targetOpen a) (c.flatPrimalOpenEquiv hc A a ha hs η)=0 := by
    rw [← c.flatPrimalOpenEquiv_d,show smoothD A (c.nativePrimalConnection hc A) η=0 from hη,map_zero]
  obtain ⟨β,hβ⟩ := OpenEuclideanForms.contractible_primitive (targetOpen a) _ hclosed
  refine ⟨(c.flatPrimalOpenEquiv hc A a ha hs).symm β,?_⟩
  apply (c.flatPrimalOpenEquiv hc A a ha hs).injective
  change c.flatPrimalOpenEquiv hc A a ha hs (smoothD A (c.nativePrimalConnection hc A) _)=_
  rw [c.flatPrimalOpenEquiv_d,LinearEquiv.apply_symm_apply,hβ]

include ha hs hcontract in
theorem flatPrimal_contractible_positive (p : ℕ) : Subsingleton (FlatPrimalDeRham.Cohomology c hc A (p+1)) := by
  let : Subsingleton (OpenEuclideanForms.PositiveCohomology (F := Fin r → ℂ) (targetOpen a) p) :=
    OpenEuclideanForms.contractible_positive_cohomology (targetOpen a)
  exact ((c.flatPrimalCohomologyEquiv hc A a ha hs (p+1)).trans
    (OpenDeRham.positiveEquiv (F := Fin r → ℂ) (targetOpen a) p)).injective.subsingleton

end ANNS.CousinData.Cocycle
