module

public import ANNS.ChapterIII.OhsawaDifference

/-! # ANNS III.2.194. Approximation in mean square by all sufficiently high powers on an open neighborhood. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3240000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
variable {L N R : HolBundle.Object A 1} (F : L.data.Frame U) (G : N.data.Frame U)
local notation "I₀" => HolBundle.Line.trivial A
local notation "E" => HolBundle.Line.power L
variable (g : Fundamental.Metric b) (h : L.data.Metric) (k : N.data.Metric)
variable {s : X → ℝ} {t : ℝ} (d : A.RealCOn ∞ s univ) (z : ∀ x ∉ U, s x = 0)
    (ht : 0 < t)
variable {F g h} (D : Prepared L h F g s t c W)
    {ρ : ℝ}
variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable {ε : ℝ}

include d z D in
theorem approximate_with_bound (Kah : g.Kahler) (v : ScalarHol A U n)
    (a : ∀ x ∈ band s t, size L h F x ≤ ρ) {j : ℕ} (hj : 0 < j) :
    ∃ w : (E j).data.Kernel ⊤ n,
      (∫ x in (W : Set X), density g (v - divide F j w) x ∂dV g) ≤
        ((j : ℝ) * c)⁻¹ * (ρ ^ j * ‖embed g (unitMetric A) n 1 (error d z D.positive v)‖ ^ 2) := by
  obtain ⟨f,hf,e⟩ := solve_error d z D Kah v a hj
  obtain ⟨w,e'⟩ := cutoff_correction g _ d z D.positive (liftPower F j v) f hf
  refine ⟨w,(difference_bound d z D v j w).trans ?_⟩
  rwa [e']

include d z D in
theorem mean_square (Kah : g.Kahler) (v : ScalarHol A U n) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∃ w : (E j).data.Kernel ⊤ n,
      (∫ x in (W : Set X), density g (v - divide F j w) x ∂dV g) < ε := by
  obtain ⟨r,hr,lt,a⟩ := band_max d D
  have e := power_decay D.lower hr.le lt
    (‖embed g (unitMetric A) n 1 (error d z D.positive v)‖ ^ 2)
  filter_upwards [e.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with j hj hp
  obtain ⟨w,hw⟩ := approximate_with_bound d z D Kah v a hp
  exact ⟨w,hw.trans_lt hj⟩

variable (F h)

theorem approximate_local (Kah : g.Kahler) (d : A.RealCOn ∞ s univ) (e : EqOn s (size L h F) U)
    (z : ∀ x ∉ U, s x = 0) (a : ∀ x ∉ U, (centralCurvature h b x).PosDef)
    (k : IsCompact K) (i : K ⊆ U) :
    ∃ W : Opens X, K ⊆ W ∧ W ≤ U ∧
      (∀ v : ScalarHol A U n, IntegrableOn (density g v) (W : Set X) (dV g)) ∧
      ∀ (v : ScalarHol A U n) (ε : ℝ), 0 < ε → ∀ᶠ j : ℕ in atTop,
        ∃ w : (E j).data.Kernel ⊤ n,
          (∫ x in (W : Set X), density g (v - divide F j w) x ∂dV g) < ε := by
  obtain ⟨m,t,c,W,l,D⟩ := prepare L h g F d e z a k i
  exact ⟨W,l,D.inside,fun v => density_integrable v D.inside
    (fun x hx => (D.far x hx).le) d z D.positive,fun v _ he => mean_square d z D Kah v he⟩

end ANNS.ChapterIII.Ohsawa
