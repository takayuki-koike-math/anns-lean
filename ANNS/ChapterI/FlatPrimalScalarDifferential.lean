module

public import ANNS.ChapterI.FlatPrimalScalarEquiv

/-! # The constructed global flat frame identifies the actual complexes

Every scalar component of the genuine native connection is the original
scalar exterior derivative, across the two potentially different atlases.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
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

theorem flatScalar_d_coordinate (p : ℕ) (η : Primal.Forms A p) (i : Fin r) (j : A.Index)
    {y : E} (hy : y ∈ (A.chart j).target) :
    ManifoldExteriorDerivative.coordinate (A.chart j) (c.flatScalarSection hc (FlatPrimalDeRham.d c hc A p η).val i) y=
      extDeriv (ManifoldExteriorDerivative.coordinate (A.chart j) (c.flatScalarSection hc η.val i)) y := by
  have he : ManifoldExteriorDerivative.coordinate (A.chart j) (c.flatScalarSection hc η.val i)=
      (fun z ↦ ScalarVectorForms.component E r p i (c.flatPrimalCoordinate hc (A.chart j) η.val z)) :=
    funext (c.flatScalar_coordinate hc η.val i (A.chart j))
  rw [c.flatScalar_coordinate,c.nativeFlatPrimalCoordinate_local_d hc A p η j hy,he,
    ScalarVectorForms.extDeriv_component E r p i _
      (((c.flatPrimalCoordinate_local_smooth hc A η j).contDiffAt
        ((A.chart j).open_target.mem_nhds hy)).differentiableAt (by simp))]

theorem toScalarComponents_d (p : ℕ) (η : Primal.Forms A p) (i : Fin r) :
    c.toScalarComponents hc A D (FlatPrimalDeRham.d c hc A p η) i=
      ManifoldDeRham.d D p (c.toScalarComponents hc A D η i) := by
  change c.toScalarComponents hc A D (FlatPrimalDeRham.d c hc A p η) i=
    ManifoldExteriorDerivative.smoothD D (c.toScalarComponents hc A D η i)
  apply ManifoldExteriorDerivative.scalarForm_injective D
  rw [scalarForm_toScalarComponents,ManifoldExteriorDerivative.smoothD_scalarForm,scalarForm_toScalarComponents]
  funext x
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  have hlocal : c.flatScalarSection hc (FlatPrimalDeRham.d c hc A p η).val i x=
      ManifoldExteriorDerivative.inChart (A.chart j) (c.flatScalarSection hc η.val i) x := by
    rw [← ChartScalarReconstruction.section_coordinate (A.chart j) (A.modelCover.chart_smooth j)
      (c.flatScalarSection hc (FlatPrimalDeRham.d c hc A p η).val i) hj]
    change (ManifoldExteriorDerivative.coordinate (A.chart j)
      (c.flatScalarSection hc (FlatPrimalDeRham.d c hc A p η).val i) (A.chart j x)).compContinuousLinearMap _=_
    rw [c.flatScalar_d_coordinate hc A p η i j ((A.chart j).map_source hj)]
    rfl
  refine hlocal.trans ?_
  let k := (D.modelCover.covers x).choose
  have hk : x ∈ (D.chart k).source := (D.modelCover.covers x).choose_spec
  have hsm := ManifoldExteriorDerivative.coordinate_smooth D (c.toScalarComponents hc A D η i) k
  rw [scalarForm_toScalarComponents] at hsm
  exact ManifoldExteriorDerivative.inChart_eq (A.chart j) (D.chart k)
    (A.modelCover.chart_smooth j) (D.modelCover.chart_smooth k) _ hj hk
    ((hsm.contDiffAt ((D.chart k).open_target.mem_nhds ((D.chart k).map_source hk))).differentiableAt (by simp))

theorem scalarComponentsEquiv_d (p : ℕ) (η : Primal.Forms A p) :
    c.scalarComponentsEquiv hc A D (p+1) (FlatPrimalDeRham.d c hc A p η)=
      (fun i ↦ ManifoldDeRham.d D p (c.scalarComponentsEquiv hc A D p η i)) :=
  funext (c.toScalarComponents_d hc A D p η)

end ANNS.CousinData.Cocycle
