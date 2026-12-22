module

public import ANNS.ChapterIII.OhsawaHessianTrace

/-! # ANNS III.2.193(i). Laplace–Beltrami and the prescribed Levi trace at a stationary point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3150000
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
variable (g : Fundamental.Metric b)

theorem center_inner (x : X) :
    letI := charted b
    letI := real b
    letI := modelBundle g
    ∀ u v, ⟪fromFrame n x u,fromFrame n x v⟫_ℝ =
      OneOne.g (g.val x) ((E n).symm u) ((E n).symm v) := by
  let := charted b
  let := real b
  let := modelBundle g
  intro u v
  have a := model_inner g x x (b.mem x) u v
  rw [b.matrix_self] at a
  have h := FiberBundle.mem_baseSet_trivializationAt (R n) (V n) x
  unfold fromFrame
  rw [Trivialization.continuousLinearEquivAt_symm_apply]
  simp only [(trivializationAt (R n) (V n) x).symmL_apply (R:=ℝ) h] at a
  exact a

theorem stationary_lap (x : X) (f : X → ℝ) :
    letI := charted b
    letI := real b
    letI := modelBundle g
    letI := model_smooth g
    ContMDiff T 𝓘(ℝ) ∞ f →
    fderiv ℝ (f ∘ (b.coord x).symm) (b.coord x x) = 0 →
    -lap (2*n) f x = 2 * traceLevi g f x := by
  let := charted b
  let := real b
  let := modelBundle g
  let := model_smooth g
  intro s c
  rw [← coe_chart b] at c
  have j : ContDiffAt ℝ 2 (f ∘ (coord b x).symm) (E n (b.coord x x)) :=
    (chart_smooth b f x s).of_le (by simp)
  have ht := (chartAt (R n) x).map_source (mem_chart_source (R n) x)
  have e := delta_at_critical (good (2*n) x) (coord b x).open_target
    (Beltrami.chart_smooth_on s x) ht (first_zero j c)
  refine e.trans ?_
  change contraction ((Beltrami.gram (2*n) x (chartAt (R n) x x))⁻¹)
    (fderiv ℝ (fderiv ℝ (f ∘ (coord b x).symm)) (E n (b.coord x x))) = _
  rw [center_gram,hessian_trace _ (g.property.1 x) (center_inner g x) j,coe_chart]
  rfl

def StationaryTrace (f : X → ℝ) : Prop :=
  ∀ x : X, fderiv ℝ (f ∘ (b.coord x).symm) (b.coord x x) = 0 → 0 < traceLevi g f x

theorem trace_immersion [T2Space X] [SecondCountableTopology X]
    [PreconnectedSpace X] [NoncompactSpace X] (p : 1 ≤ n) :
    ∃ f : X → ℝ, A.RealCOn ∞ f univ ∧ StationaryTrace g f := by
  let := charted b
  let := real b
  let := modelBundle g
  let := model_smooth g
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (R n) X
  obtain ⟨u,_,he,hh⟩ := scalar_embedding (M:=X) (n:=2*n) (by omega)
  obtain ⟨s,k⟩ := strict_radius (m:=2*n) (by omega) he hh
  refine ⟨radius u,QConvexity.RealModel.smooth b _ s,fun x c => ?_⟩
  exact pos_of_mul_pos_right ((stationary_lap g x _ s c) ▸ neg_pos.mpr (k x))
    (by norm_num : (0:ℝ) ≤ 2)

end ANNS.ChapterIII.Ohsawa.Hartogs

