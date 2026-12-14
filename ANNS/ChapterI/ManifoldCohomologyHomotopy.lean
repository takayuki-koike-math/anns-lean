module

public import ANNS.ChapterI.ManifoldHomotopyOperator

/-! # I.8.42: smooth homotopy invariance of the actual manifold de Rham quotient

Both manifolds are general, and the homotopy is smooth only near the time
cylinder. The equality of scalar-coefficient quotient maps is proved in
every degree. Nontrivial flat-bundle transport is a separate extension.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle
open scoped ContDiff Manifold Topology

namespace ANNS.ManifoldHomotopy
open ManifoldExteriorDerivative ManifoldSimplexCurrents

variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (H : Data (E := E) (M := M) (V := V) (N := N))

theorem homotopy_zero (f : SmoothForms (m := 0) A) :
    operator A D H (smoothD A f)=
      atTime A D H 1 right_mem_uIcc f-atTime A D H 0 left_mem_uIcc f := by
  apply forms_ext D
  intro j y hy
  rw [map_sub,coordinateCLM_apply D j hy,coordinateCLM_apply D j hy,
    coordinateCLM_apply D j hy,operator_coordinate A D H _ j hy,
    atTime_coordinate A D H _ _ _ j hy,atTime_coordinate A D H _ _ _ j hy,smoothD_scalarForm]
  exact ManifoldTargetHomotopy.homotopy_zero A (H.localDomain (D.chart j)).isOpen
    (H.local_smooth _ (D.modelCover.chart_smooth j)) (H.local_cylinder _)
    _ (coordinate_smooth A f) hy

theorem closed_zero_endpoints (f : SmoothForms (m := 0) A) (hf : smoothD A f=0) :
    atTime A D H 1 right_mem_uIcc f=atTime A D H 0 left_mem_uIcc f := by
  apply sub_eq_zero.mp
  have he := homotopy_zero A D H f
  rw [hf,operator_zero] at he
  exact he.symm

theorem cohomology_pullback_eq (p : ℕ) :
    ManifoldDeRham.pullback A D (fun x ↦ H.map (1,x)) (H.sliceSmooth 1 right_mem_uIcc) p=
      ManifoldDeRham.pullback A D (fun x ↦ H.map (0,x)) (H.sliceSmooth 0 left_mem_uIcc) p := by
  apply LinearMap.ext
  intro z
  obtain ⟨η,rfl⟩ := ManifoldDeRham.classOf_surjective A p z
  rw [ManifoldDeRham.pullback_classOf,ManifoldDeRham.pullback_classOf]
  cases p with
  | zero =>
    congr 1
    apply Subtype.ext
    exact closed_zero_endpoints A D H η.val η.property
  | succ p =>
    apply (ManifoldDeRham.classOf_eq_iff D (p+1) _ _).mpr
    refine ⟨operator A D H η.val,?_⟩
    apply Subtype.ext
    exact closed_primitive A D H η.val η.property

end ANNS.ManifoldHomotopy
