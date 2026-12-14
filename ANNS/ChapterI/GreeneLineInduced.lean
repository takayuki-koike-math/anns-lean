module

public import ANNS.ChapterI.GreeneLineCoordinates
public import ANNS.ChapterI.GreeneSmoothCometric

/-! # Induced metric in the scalar coefficient frame
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace FlatLine
open Module ExteriorSymbol ScalarLineForms ManifoldSimplexCurrents
open scoped ComplexConjugate
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a x : M} {p : ℕ} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

open ManifoldExteriorDerivative
attribute [local instance] Hodge.modelGroup Hodge.modelReal Hodge.modelComplex
  Hodge.oneGroup Hodge.oneReal Hodge.oneComplex Hodge.altGroup Hodge.altNorm Hodge.altComplex
variable (A : Centers n M)

def orthogonalFrame (j : A.Index) (hy : y ∈ (A.chart j).target) : Hodge.Frame n :=
  pulledBasis (basisAt n ((A.chart j).symm y))
    (inverseTangentEquiv (A.chart j) (A.modelCover.chart_smooth j) hy)

theorem frame_value (j : A.Index) (hy : y ∈ (A.chart j).target) (i : Fin n) :
    inverseTangent (A.chart j) y (orthogonalFrame A j hy i) =
      basisAt n ((A.chart j).symm y) i := by
  let L := inverseTangentEquiv (A.chart j) (A.modelCover.chart_smooth j) hy
  exact L.apply_symm_apply _

theorem entries (j : A.Index) (hy : y ∈ (A.chart j).target)
    (u : Hodge.Column n 1 p) (t : IndexTuple n p) :
    let x := (A.chart j).symm y
    let L := ((A.formCover (Fin p)).trivialization j).symmₗ ℂ x
    scalar n p x (L u) ((basisAt n x).toBasis ∘ t) =
      scalarCoordinateEquiv (E := Chart n) u (orthogonalFrame A j hy ∘ t) := by
  rw [← column_apply A j hy u (orthogonalFrame A j hy ∘ t)]
  dsimp only
  congr 1
  exact funext fun k ↦ (frame_value A j hy (t k)).symm

theorem induced_at (j : A.Index) (hy : y ∈ (A.chart j).target)
    (u v : Hodge.Column n 1 p) :
    let x := (A.chart j).symm y
    let L := ((A.formCover (Fin p)).trivialization j).symmₗ ℂ x
    (core n p x).inner (L u) (L v) = Hodge.formPair (orthogonalFrame A j hy) gauge u v := by
  rw [formPair_gauge]
  dsimp only [core,pairAt,coefficientPair,rawPair]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun t _ ↦ congrArg₂ (· * ·)
    (entries A j hy v t) (congrArg (conj : ℂ → ℂ) (entries A j hy u t)))

theorem induced (j : A.Index) (x : M) (hx : x ∈ (A.chart j).source) :
    ∃ b : Hodge.Frame n,
      (∀ ξ : TangentSpace 𝓘(ℝ,Chart n) x →L[ℝ] ℝ,
        (∑ i,Hodge.cotangent A j x ξ (b i)^2) = ‖ξ‖^2) ∧
      (∀ p (u v : Hodge.Column n 1 p),let L := ((A.formCover (Fin p)).trivialization j).symmₗ ℂ x
        (core n p x).inner (L u) (L v) = Hodge.formPair b gauge u v) := by
  have hy := (A.chart j).map_source hx
  let b := orthogonalFrame A j hy
  refine ⟨b,fun ξ ↦ ?_,fun p u v ↦ ?_⟩
  · have h (i) : Hodge.cotangent A j x ξ (b i) = ξ (basisAt n x i) := by
      have he := frame_value A j hy i
      change ξ (inverseTangent (A.chart j) (A.chart j x) (b i)) = _
      rw [he]
      congr 1
      exact congrArg (fun z ↦ basisAt n z i) ((A.chart j).left_inv hx)
    simp_rw [h]
    exact dual_square _ _
  · let hh (y : M) := (core n p y).inner
      (((A.formCover (Fin p)).trivialization j).symmₗ ℂ y u)
      (((A.formCover (Fin p)).trivialization j).symmₗ ℂ y v)
    exact (congrArg hh ((A.chart j).left_inv hx).symm).trans (induced_at A j hy u v)


end FlatLine

end ANNS.GreeneWu
