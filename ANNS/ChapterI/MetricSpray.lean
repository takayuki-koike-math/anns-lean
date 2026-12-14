module

public import ANNS.ChapterI.CoordinateMetric

/-! # I.8.3–6. Smooth Levi–Civita coefficients and geodesic spray from the metric -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.NormalGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 600000

theorem smooth_flip {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : A → E →L[ℝ] E →L[ℝ] F} {a : A}
    (hp : ContDiffAt ℝ ∞ p a) : ContDiffAt ℝ ∞ (fun t ↦ (p t).flip) a := by
  have hh := LinearIsometryEquiv.contDiff (𝕜:=ℝ) (E:=E →L[ℝ] E →L[ℝ] F) (F:=E →L[ℝ] E →L[ℝ] F)
    (n:=∞) (ContinuousLinearMap.flipₗᵢ ℝ E E F)
  exact hh.contDiffAt.comp a hp

namespace MetricData

variable (m : MetricData E) {x : E}

def koszul (x v w : E) : Dual E :=
  let d := fderiv ℝ m.g x
  (1/2:ℝ) • (d v w + d w v - (d.flip v).flip w)

theorem koszul_eval (x v w y : E) :
    m.koszul x v w y=(fderiv ℝ m.g x v w y+fderiv ℝ m.g x w v y-
      fderiv ℝ m.g x y v w)/2 := by
  simp [koszul,ContinuousLinearMap.flip_apply];ring

/-- The mixed Christoffel term determined by the metric, as a vector. -/
def gamma (x v w : E) : E := (m.g x).inverse (m.koszul x v w)

theorem gamma_scale (x v : E) (c : ℝ) : m.gamma x (c • v) (c • v)=c • c • m.gamma x v v := by
  unfold gamma
  rw [← map_smul,← map_smul]
  congr 1
  apply ContinuousLinearMap.ext
  intro y
  simp [koszul_eval]
  ring

variable [FiniteDimensional ℝ E]

theorem gamma_koszul (hx : x ∈ m.domain) (v w y : E) :
    m.g x (m.gamma x v w) y=(fderiv ℝ m.g x v w y+fderiv ℝ m.g x w v y-
      fderiv ℝ m.g x y v w)/2 := by
  rw [gamma,pair_inverse hx,koszul_eval]

theorem gamma_smooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {p u v : A → E} {a : A} (h : p a ∈ m.domain)
    (hp : ContDiffAt ℝ ∞ p a) (hu : ContDiffAt ℝ ∞ u a) (hv : ContDiffAt ℝ ∞ v a) :
    ContDiffAt ℝ ∞ (fun t ↦ m.gamma (p t) (u t) (v t)) a := by
  have hd := ((smooth_at h).fderiv_right (m:=∞) (by simp)).comp a hp
  have hf : ContDiffAt ℝ ∞ (fun t ↦ (fderiv ℝ m.g (p t)).flip (u t)) a :=
    (smooth_flip hd).clm_apply hu
  have ht : ContDiffAt ℝ ∞ (fun t ↦ ((fderiv ℝ m.g (p t)).flip (u t)).flip (v t)) a :=
    (smooth_flip hf).clm_apply hv
  exact ((inverse_smooth h).comp a hp).clm_apply
    (((((hd.clm_apply hu).clm_apply hv).add ((hd.clm_apply hv).clm_apply hu)).sub ht).const_smul (1/2:ℝ))

def spray : Spray E where
  domain := m.domain
  isOpen := m.isOpen
  accel x v := -m.gamma x v v
  smooth := by
    intro z hz
    exact ((m.gamma_smooth (p:=Prod.fst) (u:=Prod.snd) (v:=Prod.snd) hz.1
      contDiffAt_fst contDiffAt_snd contDiffAt_snd).neg).contDiffWithinAt
  homogeneous x _ v c := by simp [gamma_scale]

theorem normal {x : E} (hx : x ∈ m.domain) : Nonempty (Spray.NormalChart m.spray x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact Spray.normal_exists hx

end MetricData

end ANNS.NormalGeometry
