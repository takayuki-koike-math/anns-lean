module

public import ANNS.ChapterIII.MetricLocalLower
public import ANNS.ChapterIII.LeviScalar
public import ANNS.ChapterIII.MetricEvaluation

/-! # ANNS III.2.113. Transport of real Levi lower bounds through arbitrary framed charts. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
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
open HolBundle.Presentation.Hodge
open OneOne Bidegree.FiberHodge KodairaEmbedding Hypersurface Levi
open scoped Matrix
variable {m : ℕ} {G R S : OneOne.Mat n} {c d : ℝ}
variable {b : A.Pure n} (g : Fundamental.Metric b) (h : L.Metric) {ε : X → ℝ}
open Plurisubharmonic.Chain
variable {k : ℕ}

theorem metric_pair_change {e : OpenPartialHomeomorph X (H m)}
    {f : OpenPartialHomeomorph X (H k)}
    (he : A.Admits ⟨m,e⟩) (hf : A.Admits ⟨k,f⟩) {z : H m}
    (hz : z ∈ e.target) (hw : e.symm z ∈ f.source) (v : H m) :
    OneOne.h (baseEntries g e z) v v =
      OneOne.h (baseEntries g f (f (e.symm z)))
        (fderiv ℂ (f ∘ e.symm) z v) (fderiv ℂ (f ∘ e.symm) z v) := by
  have hm := dim_target he hz b
  have hk := dim_target hf (f.map_source hw) b
  subst m
  subst k
  rw [baseEntries_eq,baseEntries_eq]
  exact g.change he hf (show z ∈ (Pure.between e f).source from ⟨hz,hw⟩) v v

theorem pair_scale (G : OneOne.Mat n) (c : ℝ) (v : H n) :
    OneOne.h ((c : ℂ) • G) v v = (c : ℂ) * OneOne.h G v v := by
  simp only [h_matrix,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem pull_order {F : H m → H n} {f : H n → ℝ} {z : H m} {T : OneOne.Mat m}
    (hF : AnalyticAt ℂ F z) (hf : ContDiffAt ℝ 2 f (F z))
    (hG : G.IsHermitian) (hT : T.IsHermitian)
    (ht : ∀ v, OneOne.h T v v =
      OneOne.h G (fderiv ℂ F z v) (fderiv ℂ F z v))
    (hb : (Strict.matrix f (F z) - (c : ℂ) • G).PosSemidef) :
    (Strict.matrix (f ∘ F) z - (c : ℂ) • T).PosSemidef := by
  have hc := hf.comp z (hF.contDiffAt.restrict_scalars ℝ)
  apply (matrix_order_re (Plurisubharmonic.hermitian hc)
    (real_smul_hermitian hT c)).mpr
  intro v
  rw [pull_levi hf hF,pair_scale,ht,← pair_scale]
  exact (matrix_order_re (Plurisubharmonic.hermitian hf)
    (real_smul_hermitian hG c)).mp hb _

theorem frame_pull (a d : L.Display) (ha : x ∈ a.base) (hd : x ∈ d.base)
    {f : H a.dim → ℝ} (hf : ContDiffAt ℝ 2 f (a.e x))
    (hb : (Strict.matrix f (a.e x) - (c : ℂ) • (a.baseMetric g).m (a.e x)).PosSemidef) :
    (Strict.matrix (f ∘ (a.e ∘ d.e.symm)) (d.e x) -
      (c : ℂ) • (d.baseMetric g).m (d.e x)).PosSemidef := by
  have he := d.e.left_inv (d.source hd)
  have hx : d.e.symm (d.e x) ∈ a.base := by rwa [he]
  have hF := d.analytic (d.to_domain hd) (good_chart a.admitted (a.source hx))
  refine pull_order (G := (a.baseMetric g).m (a.e x)) (F := a.e ∘ d.e.symm) hF ?_
    ((a.baseMetric g).pos _ (a.to_domain ha)).isHermitian
    ((d.baseMetric g).pos _ (d.to_domain hd)).isHermitian ?_ ?_
  · rwa [Function.comp_apply,he]
  · intro v
    have h := metric_pair_change g d.admitted a.admitted
      (d.e.map_source (d.source hd)) (a.source hx) v
    rw [he] at h
    exact h
  rwa [Function.comp_apply,he]

theorem shift_zero (h : L.Metric) (a d : L.Display) (ha : x ∈ a.base) (hd : x ∈ d.base) :
    Strict.matrix ((h.weight d - h.weight a) ∘ d.e.symm) (d.e x) = 0 :=
  (Pluriharmonic.at_iff.mp ((Atlas.pluri_iff d.admitted (d.source hd)).mp
    (h.weight_shift a d x ⟨ha,hd⟩))).2

theorem weight_in (h : L.Metric) (a d : L.Display) (ha : x ∈ a.base) (hd : x ∈ d.base) :
    ContDiffAt ℝ ∞ (h.weight a ∘ d.e.symm) (d.e x) := by
  have he := d.e.left_inv (d.source hd)
  have hx : d.e.symm (d.e x) ∈ a.base := by rwa [he]
  have ht := (h.smooth_weight a).contDiffAt (a.domain.isOpen.mem_nhds (a.to_domain hx))
  apply (ht.comp (d.e x) (coordinate_change d a hd ha)).congr_of_eventuallyEq
  filter_upwards [(d.e.continuousAt_symm (d.e.map_source (d.source hd))).eventually
    (a.e.open_source.eventually_mem (a.source hx))] with z hz
  simp only [Function.comp_apply,a.e.left_inv hz]

theorem shift_smooth (h : L.Metric) (a d : L.Display) (ha : x ∈ a.base) (hd : x ∈ d.base) :
    ContDiffAt ℝ ∞ ((h.weight d - h.weight a) ∘ d.e.symm) (d.e x) :=
  (weight_in h d d hd hd).sub (weight_in h a d ha hd)

end ANNS.ChapterIII.MetricRegularization
