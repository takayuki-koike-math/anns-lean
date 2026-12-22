module

public import ANNS.ChapterIII.MetricScaleChange
public import ANNS.ChapterIII.SingularFrameRegularization

/-! # ANNS III.2.113. Framed balls and their unpenalized relative weights. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2140000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexTangent Filter Set Function Atlas HolBundle HolBundle.Presentation Bundle
open Plurisubharmonic Plurisubharmonic.Representation Plurisubharmonic.Mollifier
open MeasureTheory _root_.Metric
open scoped Topology Manifold ContDiff Classical ComplexOrder ComplexConjugate

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {L : Presentation A V 1}
    {x y : X} {n : ℕ}

/-- A chart with room to convolve on every point of the inner ball. -/
structure WeightChart (L : Presentation A V 1) where
  a : L.Display
  z : H a.dim
  r : ℝ
  R : ℝ
  pos : 0 < r
  lt : r < R
  room : closedBall z R ⊆ a.domain

theorem ref_cont (h : L.Metric) (a : L.Display) (hx : x ∈ a.base) :
    ContinuousAt (h.weight a) x := by
  have h₁ := (h.smooth_weight a).continuousOn.continuousAt
    (a.domain.isOpen.mem_nhds (a.to_domain hx))
  apply (h₁.comp (a.e.continuousAt (a.source hx))).congr_of_eventuallyEq
  filter_upwards [a.base.isOpen.mem_nhds hx] with y hy
  simp [a.e.left_inv (a.source hy)]

namespace WeightChart

variable (d : WeightChart L)

def region : Set X := (d.a.base : Set X) ∩ d.a.e ⁻¹' ball d.z d.r

theorem open_region : IsOpen d.region := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact inter_mem (d.a.base.isOpen.mem_nhds hx.1)
    (d.a.e.continuousAt (d.a.source hx.1) (isOpen_ball.mem_nhds hx.2))

theorem cover (L : Presentation A V 1) (x : X) :
    ∃ d : WeightChart L, x ∈ d.region := by
  obtain ⟨a,ha⟩ := L.displays_cover x
  obtain ⟨R,hR,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (a.domain.isOpen.mem_nhds (a.to_domain ha))
  exact ⟨⟨a,a.e x,R/2,R,half_pos hR,half_lt_self hR,hs⟩,ha,mem_ball_self (half_pos hR)⟩

theorem compact_support {K : Set X} (hk : IsClosed K) (hs : K ⊆ d.region) :
    IsCompact K := by
  have hc := (isCompact_closedBall d.z d.R).image_of_continuousOn
    (d.a.e.continuousOn_symm.mono (fun _ hy => (d.room hy).1))
  apply hc.of_isClosed_subset hk
  intro x hx
  obtain ⟨hb,hr⟩ := hs hx
  exact ⟨d.a.e x,closedBall_subset_closedBall d.lt.le (ball_subset_closedBall hr),
    d.a.e.left_inv (d.a.source hb)⟩

theorem inner : ball d.z d.r ⊆ d.a.domain :=
  ball_subset_closedBall.trans ((closedBall_subset_closedBall d.lt.le).trans d.room)

theorem symm_region {z : H d.a.dim} (hz : z ∈ ball d.z d.r) : d.a.e.symm z ∈ d.region :=
  ⟨d.a.from_domain (d.inner hz), by
    change d.a.e (d.a.e.symm z) ∈ ball _ _
    rwa [d.a.e.right_inv (d.inner hz).1]⟩

def spanRadius := (d.R - d.r)/2

theorem span_pos : 0 < d.spanRadius := half_pos (sub_pos.mpr d.lt)

variable (s : L.SingularMetric)

def truncated : H d.a.dim → ℝ :=
  (closedBall d.z d.R).indicator (s.weight d.a ∘ d.a.e.symm)

theorem integrable : Integrable (d.truncated s) volume :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    ((s.local_L1 d.a).integrableOn_compact_subset d.room (isCompact_closedBall _ _))

theorem represents (hp : s.Semipositive) :
    RepOn (ball d.z d.r) (d.truncated s) (s.pshWeight d.a hp ∘ d.a.e.symm) := by
  have h : RepOn d.a.domain (s.weight d.a ∘ d.a.e.symm)
      (s.pshWeight d.a hp ∘ d.a.e.symm) :=
    (s.represents_weight d.a hp).coords s d.a d.a.admitted le_rfl (fun _ hz => d.a.source hz)
  refine ⟨h.psh.mono d.inner,?_⟩
  filter_upwards [(h.mono d.inner).ae,ae_restrict_mem measurableSet_ball] with y hy hy'
  simpa only [Plane.ofReal,truncated,indicator_of_mem
    (closedBall_subset_closedBall d.lt.le (ball_subset_closedBall hy'))] using hy

def raw (j : ℕ) (x : X) : ℝ := s.mollified d.a d.z d.r d.R j (d.a.e x)

def relative (j : ℕ) (x : X) : ℝ := d.raw s j x - s.reference.weight d.a x

theorem raw_eq (j : ℕ) (x : X) :
    d.raw s j x = smooth (radius d.spanRadius j) (d.truncated s) (d.a.e x) := rfl

theorem raw_smooth (j : ℕ) : ContDiff ℝ ∞ (s.mollified d.a d.z d.r d.R j) :=
  smooth_contDiff (radius_pos d.span_pos j) (d.integrable s).locallyIntegrable

theorem relative_cont (j : ℕ) (hx : x ∈ d.region) :
    ContinuousAt (d.relative s j) x :=
  ((d.raw_smooth s j).continuous.continuousAt.comp (d.a.e.continuousAt (d.a.source hx.1))).sub
    (ref_cont s.reference _ hx.1)

theorem relative_anti (hp : s.Semipositive) (hx : x ∈ d.region) :
    Antitone (fun j => d.relative s j x) :=
  fun _ _ hij => sub_le_sub_right
    ((s.regularization d.a hp d.lt d.room).decreases _ hx.2 hij) _

end WeightChart

end ANNS.ChapterIII.MetricRegularization
