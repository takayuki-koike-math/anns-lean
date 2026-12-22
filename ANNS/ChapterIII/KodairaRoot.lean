module

public import ANNS.ChapterIII.KodairaPowerWeight

/-! # ANNS III.2.136. Taking the smooth positive m-th root of an arbitrary metric on a power -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open ANNS.Projective
open scoped LinearAlgebra.Projectivization
open ProjectiveMetric ProjectiveMetric.QuotientLine
open Function
variable (L : HolBundle.Object A 1)
set_option maxHeartbeats 2100000

open Hodge Plurisubharmonic Plurisubharmonic.Strict
open scoped ContDiff ComplexOrder
variable (h : L.data.Metric)


theorem strict_scale {r : X → ℝ} (hr : A.RealCAt ∞ r x)
    (hp : A.StrictPshAt (Plane.ofReal r) x) {t : ℝ} (ht : 0 < t) :
    A.StrictPshAt (Plane.ofReal (t • r)) x := by
  let b := A.chart x
  let w := r ∘ b.e.symm
  have hd : ContDiffAt ℝ 2 w (b.e x) :=
    (show ContDiffAt ℝ ∞ w (b.e x) from hr).of_le (by simp)
  have hs : ContDiffAt ℝ 2 (t • w) (b.e x) := contDiffAt_const.smul hd
  change StrictAt (Plane.ofReal (t • w)) (b.e x)
  change StrictAt (Plane.ofReal w) (b.e x) at hp
  rw [strict_iff_at hs,matrix_smul hd]
  exact ((strict_iff_at hd).mp hp).smul ht

theorem smooth_ratio (k : L.data.Metric) : A.RealCOn ∞ (h.ψ k) univ := by
  intro z _
  obtain ⟨a,ha⟩ := L.data.displays_cover z
  exact (realC_iff a.admitted (a.source ha)).mpr
    ((h.psi_smooth k a).contDiffAt (a.domain.isOpen.mem_nhds (a.to_domain ha)))

variable [T2Space X] [ParacompactSpace X]
    (k : (HolBundle.Line.power L m).data.Metric)

theorem root_smooth :
    A.RealCOn ∞ ((m : ℝ)⁻¹ • (powerMetric L h m).ψ k) univ := by
  intro z _
  have hr := smooth_ratio (HolBundle.Line.power L m) (powerMetric L h m) k z trivial
  unfold RealCAt RealCIn at *
  exact contDiffAt_const.smul hr

def rootMetric : L.data.Metric := LineWeights.shift h (root_smooth L h k)

theorem root_weight (hm : 0 < m) (d : L.data.Display) (hx : x ∈ d.base) :
    ∃ a : (HolBundle.Line.power L m).data.Display,x ∈ a.base ∧
      (rootMetric L h k).weight d =ᶠ[𝓝 x] (m : ℝ)⁻¹ • k.weight a := by
  obtain ⟨a,ha,he⟩ := powerWeight L h d hx m
  refine ⟨a,ha,?_⟩
  filter_upwards [he,a.base.isOpen.eventually_mem ha,d.base.isOpen.eventually_mem hx] with y hy hu hv
  rw [rootMetric,LineWeights.shift_weight h _ d hv,Pi.add_apply,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul,(powerMetric L h m).psi_apply k a hu,hy]
  have hn : (m:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem root_positive (hm : 0 < m) (hk : k.IsPositive) :
    (rootMetric L h k).IsPositive := by
  apply (positive_iff_displays _).mpr
  intro d
  apply ((rootMetric L h k).strict_iff_curvature d).mp
  intro z hz
  obtain ⟨a,ha,he⟩ := root_weight L h k hm d hz
  have hh := (k.strict_iff_curvature a).mpr ((positive_iff_displays k).mp hk a) _ ha
  have hs := strict_scale (weight_smooth (HolBundle.Line.power L m) a k ha) hh
    (show 0 < (m:ℝ)⁻¹ by positivity)
  unfold StrictPshAt StrictIn at *
  apply hs.congr
  filter_upwards [((A.chart z).e.tendsto_symm (A.mem z)).eventually he] with t ht
  exact congrArg (fun r : ℝ => (r : WithBot ℝ)) ht.symm

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
