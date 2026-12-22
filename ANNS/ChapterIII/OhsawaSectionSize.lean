module

public import ANNS.ChapterIII.OhsawaSectionFrame

/-! # ANNS III.2.194. Global smoothness of the squared length including the whole zero locus. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2840000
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
variable (σ : Global L) (h : L.data.Metric) (g : Fundamental.Metric b)
variable (hn : ∀ x ∈ U, ev L x σ ≠ 0)
open DivisorMetric

theorem section_size (x : X) (hx : x ∈ U) :
    sizeSq σ h x = size L h (sectionFrame σ hn) x := by
  rw [size,section_write σ hn hx]
  rfl

theorem section_zero (hx : ev L x σ = 0) : sizeSq σ h x = 0 := by
  rw [sizeSq,hx,map_zero]
  rfl

theorem section_size_smooth : A.RealCOn ∞ (sizeSq σ h) univ := by
  intro x _
  obtain ⟨a,ha⟩ := L.data.displays_cover x
  apply (Atlas.realC_iff a.admitted (a.source ha)).mpr
  have hz := a.to_domain ha
  have e : ContDiffAt ℝ ∞ (equation σ a) (a.e x) :=
    ((analytic_equation σ a) _ hz).contDiffAt.restrict_scalars ℝ
  have j := (h.smooth_lengthSq a).contDiffAt (a.domain.isOpen.mem_nhds hz)
  apply ((e.norm_sq ℂ).mul j).congr_of_eventuallyEq
  filter_upwards [a.domain.isOpen.eventually_mem hz] with w hw
  exact size_formula σ h a (a.from_domain hw)

def complement (σ : Global L) : Opens X where
  carrier := {x | ev L x σ ≠ 0}
  is_open' := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨a,ha⟩ := L.data.displays_cover x
    let f := fun y => evalFrame L a.frame y σ
    have e : f x ≠ 0 := mt (eval_zero_iff _ _ (a.valid ha) σ).mp hx
    have ht := ((eval_good L a.frame σ (a.valid ha)).continuousAt.eventually
      (eventually_ne_nhds e)).and (a.base.isOpen.eventually_mem ha)
    obtain ⟨T,t,o,m⟩ := mem_nhds_iff.mp ht
    refine ⟨T,fun y hy => ?_,o,m⟩
    exact mt (eval_zero_iff _ _ (a.valid (t hy).2) σ).mpr (t hy).1

theorem nonzero (x : X) (hx : x ∈ complement σ) : ev L x σ ≠ 0 := hx

abbrev canonicalFrame := sectionFrame σ (nonzero σ)

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem section_approximation (Kah : g.Kahler) (a : ∀ x, ev L x σ = 0 →
      (centralCurvature h b x).PosDef) (v : ScalarHol A (complement σ) n)
    (k : IsCompact K) (i : K ⊆ complement σ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∃ w : (E j).data.Kernel ⊤ n,
      ∀ x ∈ K, density g (v - divide (canonicalFrame σ) j w) x < ε :=
  uniform_approximation (canonicalFrame σ) h Kah (section_size_smooth σ h)
    (fun x hx => section_size σ h (nonzero σ) x hx)
    (fun _ hx => section_zero σ h (not_not.mp hx))
    (fun x hx => a x (not_not.mp hx)) v k i he

end ANNS.ChapterIII.Ohsawa

