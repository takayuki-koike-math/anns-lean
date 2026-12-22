module

public import ANNS.ChapterIII.OhsawaRealTangent

/-! # ANNS III.2.193(i). Smooth metric and pointwise formula on the real tangent bundle. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3580000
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
variable (g : Fundamental.Metric b)

theorem model_bounded (x : X) :
    letI := charted b
    IsVonNBounded ℝ {u : V n x | modelPair g x u u < 1} := by
  let := charted b
  let e := (E n).trans (tangentSpaceCastModel T x).symm
  refine ((real_bounded (g.val x) (g.property.1 x)).image e.toContinuousLinearMap).subset ?_
  exact fun u hu => ⟨e.symm u,hu,e.apply_symm_apply u⟩

def modelMetric :
    letI := charted b
    letI := real b
    ContMDiffRiemannianMetric T ∞ (R n) (V n (X:=X)) := by
  let := charted b
  let := real b
  refine {
    inner := modelPair g
    symm := fun x u v => g_symm (g.property.1 x).isHermitian
      ((E n).symm ((tangentSpaceCastModel T x) v)) ((E n).symm ((tangentSpaceCastModel T x) u))
    pos := fun x u hu => g_pos (g.property.1 x) _
      ((E n).symm.map_ne_zero_iff.mpr ((tangentSpaceCastModel T x).map_ne_zero_iff.mpr hu))
    isVonNBounded := model_bounded g
    contMDiff := ?_ }
  intro p
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id,?_⟩
  let m := fun w => convertPair n
    (realMatrix (b.matrixIn g.val (b.coord p) ((E n).symm w)))
  have hs : ContMDiffAt T 𝓘(ℝ,R n →L[ℝ] R n →L[ℝ] ℝ) ∞ m (coord b p p) := by
    apply contMDiffAt_iff_contDiffAt.mpr
    have z : (E n).symm (coord b p p) ∈ (b.coord p).target := by
      change (E n).symm (E n (b.coord p p)) ∈ _
      rw [(E n).symm_apply_apply]
      exact (b.coord p).map_source (b.mem p)
    have k : ContDiff ℝ ∞ (convertPair n) := ContinuousLinearMap.contDiff (𝕜:=ℝ)
      (E:=H n →L[ℝ] H n →L[ℝ] ℝ) (F:=R n →L[ℝ] R n →L[ℝ] ℝ)
      (convertPair n).toContinuousLinearMap
    exact k.contDiffAt.comp _
      ((g.real_smooth (b.admitted _) z).comp _ (E n).symm.contDiff.contDiffAt)
  have hm : ContMDiffAt T T ∞ (coord b p) p := contMDiffAt_extChartAt (I:=T)
  apply (hs.comp p hm).congr_of_eventuallyEq
  filter_upwards [(coord b p).open_source.eventually_mem (b.mem p)] with y hy
  have hx : y ∈ (chartAt (R n) p).source := hy
  ext v w
  rw [inCoordinates_apply_eq₂ hx hx (mem_univ y)]
  simp only [Trivial.fiberBundle_trivializationAt',Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  simp only [← (trivializationAt (R n) (V n) p).symmL_apply (R:=ℝ) hx]
  change _ = convertPair n (realMatrix
    (b.matrixIn g.val (b.coord p) ((E n).symm (E n (b.coord p y))))) v w
  rw [(E n).symm_apply_apply]
  exact model_inner g p y hy v w

abbrev modelBundle :
    letI := charted b
    RiemannianBundle (V n (X:=X)) :=
  letI := charted b
  letI := real b
  ⟨(modelMetric g).toRiemannianMetric⟩

theorem model_smooth :
    letI := charted b
    letI := real b
    letI := modelBundle g
    IsContMDiffRiemannianBundle T ∞ (R n) (V n (X:=X)) := by
  unfold modelBundle
  infer_instance

end ANNS.ChapterIII.Ohsawa.Hartogs

