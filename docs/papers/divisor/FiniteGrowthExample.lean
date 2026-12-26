import Bridges.FiniteGrowth

/-!
# Reading the finite growth threshold in the order convention of ANNS

Run this file in the manifold workspace of the Koike–Takakura supplement
(arXiv:2612.26812). Its Theorem 1.3 (2) uses both parts of ANNS V.4.6.
-/

namespace DivisorNeighborhoods.VersionSeven.Examples

open ANNS.ChapterIII ComplexTangent ComplexGeometry AnalyticGeometry
open Lecture Lecture.WeilOrder Lecture.WeilFrames
open ANNS.ChapterIV.SmoothCurve
open scoped Manifold ContDiff ENNReal

attribute [local instance] Gamma.SurfaceModel.paired Gamma.SurfaceModel.manifold

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 360000

/-- Specialize the infimum formula to a curve of finite Ueda type `m`.
The reference metric can be chosen after the order has been fixed. -/
theorem finiteGrowthThreshold
    {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] {A : ComplexGeometry.Atlas X} (h : A.Pure 2)
    {D : Weil.Divisor A.object} (hd : Weil.Effective D)
    (hred : ∀ P, D.val P ≠ 0 → D.val P = 1)
    (hs : IsSubmanifold A (supportOf A D))
    (hY : IsCompact (supportOf A D)) (hc : IsConnected (supportOf A D))
    (hk : HasKahlerNeighborhood h (supportOf A D)) {J : Type} {m : ℕ} :
    letI := h.charted
    letI := h.complex ∞
    let F := WeilFrames.choose A hd
    let Y := supportOf A D
    UnitaryNormal Y J → FiniteType Y m →
    ∀ H₀ : Reference (F.frames.bundle h),
      sInf (curveExponents h Y hY.isClosed
        (H₀.radius F.cover (F.frames.equations h))) = (m : ℝ≥0∞) := by
  let := h.charted
  let := h.complex ∞
  intro F Y N hm H₀
  have hreg := smooth_curve_anns h hd hred hs hY
  have htype := (finiteType_iff_intrinsic h hY hs hc.nonempty hreg hm.1).mp hm
  have hgrowth := theorem_1_3_2_normal h hd hred hs hY hk hc N H₀
  rw [← hgrowth, htype, ENat.toENNReal_coe]

#print axioms finiteGrowthThreshold

end DivisorNeighborhoods.VersionSeven.Examples
