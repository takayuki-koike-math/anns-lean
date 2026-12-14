module

public import ANNS.ChapterI.ManifoldSmoothContraction
public import ANNS.ChapterI.ManifoldSingularDegreeZero
public import ANNS.ChapterI.SingularCohomologyScalars
public import Mathlib.Topology.Homotopy.Contractible

/-! # I.8.54 on general manifolds with an actual smooth contraction

The supplied smooth homotopy near the time cylinder produces ordinary
topological contractibility. The actual manifold primitives and ordinary
continuous singular homology then give the comparison in positive degrees.
Degree zero uses the existing locally constant, value-normalized map.
This is scalar cohomology and does not require a single global chart.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Bundle
open scoped ContDiff Manifold Topology

namespace ANNS.ManifoldHomotopy.Data

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (H : ManifoldHomotopy.Data (E := E) (M := M) (V := E) (N := M)) (a : M)
    (h0 : (fun x ↦ H.map (0,x))=fun _ ↦ a) (h1 : (fun x ↦ H.map (1,x))=id)

def contractionHomotopy : ContinuousMap.Homotopy (ContinuousMap.const M a) (ContinuousMap.id M) where
  toFun z := H.map ((z.1 : ℝ),z.2)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have ht : (z.1 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le zero_le_one] using z.1.property
    have hH : ContinuousAt H.map ((z.1 : ℝ),z.2) :=
      (H.smoothAt (z.1 : ℝ) ht z.2).continuousAt
    have hinc : ContinuousAt (fun w : unitInterval × M ↦ ((w.1 : ℝ),w.2)) z :=
      (continuous_subtypeVal.comp continuous_fst).continuousAt.prodMk continuous_snd.continuousAt
    exact ContinuousAt.comp (f := fun w : unitInterval × M ↦ ((w.1 : ℝ),w.2)) hH hinc
  map_zero_left x := congrFun h0 x
  map_one_left x := congrFun h1 x

include H a h0 h1 in
theorem contractionContractibleSpace : ContractibleSpace M :=
  (contractible_iff_id_nullhomotopic M).mpr ⟨a,⟨(contractionHomotopy H a h0 h1).symm⟩⟩

end ANNS.ManifoldHomotopy.Data

namespace ANNS.ManifoldHomotopy

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (H : Data (E := E) (M := M) (V := E) (N := M)) (a : M)
    (h0 : (fun x ↦ H.map (0,x))=fun _ ↦ a) (h1 : (fun x ↦ H.map (1,x))=id)

def contractionSingularEquiv : (p : ℕ) → ManifoldDeRham.Cohomology A p ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology M ℂ p
  | 0 => ManifoldZeroCohomology.singularAllComponentsEquiv A
  | p+1 => by
    letI : ContractibleSpace M := H.contractionContractibleSpace a h0 h1
    letI : Subsingleton (ManifoldDeRham.Cohomology A (p+1)) :=
      contraction_positive_subsingleton A H a h0 h1
    letI : Subsingleton (AlgebraicTopology.SingularCohomology M ℂ (p+1)) :=
      AlgebraicTopology.singularCohomology_positive_of_contractible M ℂ (p+1) (Nat.succ_ne_zero p)
    exact LinearEquiv.ofSubsingleton _ _

theorem contractionSingularEquiv_zero : contractionSingularEquiv A H a h0 h1 0=
    ManifoldZeroCohomology.singularAllComponentsEquiv A := rfl

theorem contractionSingularEquiv_normalization (f : ManifoldDeRham.cycles A 0) (x : M) :
    letI := ChartedSpace.locallyPathConnectedSpace E M
    AlgebraicTopology.singularLocallyConstantEquiv M ℂ
      (contractionSingularEquiv A H a h0 h1 0 (ManifoldDeRham.classOf A 0 f)) x=
        ManifoldZeroCohomology.value A f.val x :=
  ManifoldZeroCohomology.singularAllComponentsEquiv_normalization A f x

theorem contractionSingularEquiv_independent
    (H' : Data (E := E) (M := M) (V := E) (N := M)) (a' : M)
    (h0' : (fun x ↦ H'.map (0,x))=fun _ ↦ a') (h1' : (fun x ↦ H'.map (1,x))=id)
    (p : ℕ) : contractionSingularEquiv A H a h0 h1 p=contractionSingularEquiv A H' a' h0' h1' p := by
  cases p with
  | zero => rfl
  | succ p =>
    let : ContractibleSpace M := H.contractionContractibleSpace a h0 h1
    let : Subsingleton (AlgebraicTopology.SingularCohomology M ℂ (p+1)) :=
      AlgebraicTopology.singularCohomology_positive_of_contractible M ℂ (p+1) (Nat.succ_ne_zero p)
    apply LinearEquiv.ext
    intro x
    exact Subsingleton.elim _ _

end ANNS.ManifoldHomotopy
