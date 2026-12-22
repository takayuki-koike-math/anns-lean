module

public import ANNS.ChapterIII.OhsawaCompact

/-! # ANNS III.2.194. Uniform approximation in the positive line bundle formulation. -/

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

omit [T2Space X] in
theorem normSq_cut_eq (v : ScalarHol A U n) (l : W ≤ U) (a : ∀ x ∈ W, 2*t ≤ s x) :
    squareIntegral g W (asTest (truncate d z ht v.val)) =
      ∫ x in (W : Set X), density g v x ∂dV g :=
  setIntegral_congr_fun W.isOpen.measurableSet fun _ hx =>
    density_cut d z ht v (l hx) (a _ hx)

include d z D in
theorem uniform_power (Kah : g.Kahler) (k : IsCompact K) (i : K ⊆ W)
    (v : ScalarHol A U n) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∃ w : (E j).data.Kernel ⊤ n,
      ∀ x ∈ K, density g (v - divide F j w) x < ε := by
  obtain ⟨δ,hδ,e⟩ := uniform_small g k i he
  filter_upwards [mean_square d z D Kah v hδ] with j hj
  obtain ⟨w,hw⟩ := hj
  let u := v - divide F j w
  have r (x : X) (hx : x ∈ W) := (D.far x hx).le
  let t' := asTest (truncate d z D.positive u.val)
  have t₀ : closedOn W t' := error_inner d z D.positive u D.inside r
  have t₁ : squareIntegral g W t' < δ :=
    (normSq_cut_eq d z D.positive u D.inside r).trans_lt hw
  refine ⟨w,fun x hx => ?_⟩
  exact (density_cut (g:=g) d z D.positive u (D.inside (i hx)) (r _ (i hx))).symm.trans_lt
    (e t' t₀ t₁ x hx)

variable (F h)

theorem uniform_approximation (Kah : g.Kahler) (d : A.RealCOn ∞ s univ)
    (e : EqOn s (size L h F) U) (z : ∀ x ∉ U, s x = 0)
    (a : ∀ x ∉ U, (centralCurvature h b x).PosDef)
    (v : ScalarHol A U n) (k : IsCompact K) (i : K ⊆ U) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∃ w : (E j).data.Kernel ⊤ n,
      ∀ x ∈ K, density g (v - divide F j w) x < ε := by
  obtain ⟨m,t,c,W,l,D⟩ := prepare L h g F d e z a k i
  exact uniform_power d z D Kah k l v he

end ANNS.ChapterIII.Ohsawa

