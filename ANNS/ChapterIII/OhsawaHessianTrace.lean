module

public import ANNS.ChapterIII.OhsawaCoframeReal

/-! # ANNS III.2.193(i). The metric contraction of a real Hessian is twice the Levi trace. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2750000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

open ComplexTangent ComplexGeometry Filter Set Bundle Bornology Manifold
open QConvexity.RealModel OneOne
open Fundamental.Metric
open scoped ContDiff Manifold Topology Bundle InnerProductSpace ComplexOrder ComplexConjugate
set_option synthInstance.maxHeartbeats 430000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4800
set_option backward.defeqAttrib.useBackward true
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
local notation "T" => 𝓘(ℝ,R n)
open scoped Matrix
open Bidegree.FiberHodge Plurisubharmonic Plurisubharmonic.Chain Jet
open ANNS.GreeneWu ANNS.GreeneWu.Beltrami
variable {G M : OneOne.Mat n}

theorem sum_columns (d : Coframe G M) {f : R n → ℝ} {z : H n}
    (s : ContDiffAt ℝ 2 f (E n z)) (m : M = Strict.matrix (f ∘ E n) z) :
    (∑ i, sndD f (E n z) (realColumn d i) (realColumn d i)) =
      4 * traceForm G M := by
  rw [← (finProdFinEquiv (m:=2) (n:=n)).sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_two,← Finset.sum_add_distrib,coframe_trace d,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [even_column,odd_column]
  exact paired_value d s m i

theorem hessian_trace {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (L : R n ≃L[ℝ] Y) (hg : G.PosDef)
    (e : ∀ u v, ⟪L u,L v⟫_ℝ = OneOne.g G ((E n).symm u) ((E n).symm v))
    {f : R n → ℝ} {z : H n} (s : ContDiffAt ℝ 2 f (E n z)) :
    contraction ((Matrix.gram ℝ (tangentFrame L))⁻¹)
      (fderiv ℝ (fderiv ℝ f) (E n z)) =
      2 * traceForm G (Strict.matrix (f ∘ E n) z) := by
  let d := increasingFrame hg (Plurisubharmonic.hermitian (s.comp (f:=⇑(E n)) z (E n).contDiff.contDiffAt))
  have t := twice_contraction L (realColumn d) (fun i j => (e _ _).trans (real_column_inner d i j))
    (fderiv ℝ (fderiv ℝ f) (E n z))
  have h := sum_columns d s rfl
  unfold sndD at h
  rw [h] at t
  linarith

end ANNS.ChapterIII.Ohsawa.Hartogs

