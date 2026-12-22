module

public import ANNS.ChapterIII.UniformDirControlMeans

/-! # ANNS III.2.176. Propagation of the mean and a finite union bound. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
variable {c d : (X → ℝ) → ℝ} {K L : Set X}


namespace Controlled

variable [T2Space X]

theorem union (hK : IsCompact K) (hL : IsCompact L)
    (hk : D.Controlled K c) (hl : D.Controlled L c) : D.Controlled (K ∪ L) c := by
  obtain ⟨M,hm,h⟩ := hk
  obtain ⟨N,hn,j⟩ := hl
  refine ⟨M+N,add_nonneg hm hn,fun u hu => ?_⟩
  have he : D.deviation (K ∪ L) u (c u) =
      D.deviation (K \ L) u (c u) + D.deviation L u (c u) := by
    have hd : Disjoint (K \ L) L := disjoint_sdiff_left
    exact (congrArg (fun s => D.deviation s u (c u)) sdiff_union_self.symm).trans
      (setIntegral_union hd hL.measurableSet ((int hu hK _).mono_set sdiff_subset)
        (int hu hL _))
  rw [he,add_mul]
  exact add_le_add ((monotone hu hK sdiff_subset _).trans (h u hu)) (j u hu)

theorem move_mean (hK : IsCompact K) (hL : IsCompact L) (hc : D.Controlled K c)
    (hd : D.Controlled L d) (h : 0 < D.μ.real (K ∩ L)) : D.Controlled L c := by
  obtain ⟨M,hm,hc⟩ := hc
  obtain ⟨N,hn,hd⟩ := hd
  refine ⟨2 * (N + D.μ.real L * (2 * (M+N) / D.μ.real (K ∩ L))),by positivity,
    fun u hu => ?_⟩
  have he : (d u - c u)^2 ≤ 2 * (M+N) / D.μ.real (K ∩ L) * D.total u := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h,mul_comm]
    refine le_trans (compare hu (hK.inter hL) (c u) (d u)) ?_
    rw [mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add
      ((monotone hu hK inter_subset_left _).trans (hc _ hu))
      ((monotone hu hL inter_subset_right _).trans (hd _ hu))) (by norm_num)
  refine le_trans (shift hu hL (c u) (d u)) ?_
  rw [mul_assoc,add_mul,mul_assoc (D.μ.real L)]
  exact mul_le_mul_of_nonneg_left (add_le_add (hd u hu)
    (mul_le_mul_of_nonneg_left he measureReal_nonneg)) (by norm_num)

end Controlled

end Surface

end ANNS.ChapterIII.Uniformization
