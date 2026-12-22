module

public import ANNS.ChapterIII.OhsawaNormContraction

/-! # ANNS III.2.192. Passage to the minimal graph on the original, possibly incomplete, metric. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2780000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)] {P : Presentation A V 1}
variable {b : A.Pure n} (g : Fundamental.Metric b) {h k : P.Metric}
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
variable {M c : ℝ}
variable {χ : X → ℝ}
local notation "L₀" => ProductBundle.bundle A 1
open Atlas Atlas.Pure

open Dolbeault
local notation "ℒ" => ScalarForms.line A
local notation "𝕙" => Ohsawa.flatLine b
open scoped Matrix
variable {K : Set X} {i j l : ℕ}
open ScalarForms (line)
open ScalarForms.Smooth (Sections coeff coeff_bar coeff_ext bar standard_metric)

open Serre
variable {Ω : Opens X}
local notation "𝒪ₚ" b:arg Ω:arg => Atlas.open_pure b Ω
local notation "∂₀" Ω:arg => frontier (Ω : Set X)

open WithLp DisplayProbe DisplayProbe.ChernPart

def ApproximatePair {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : L2Forms g h p q) (v : L2Forms g h p (q+1)) : Prop :=
  ∃ a : ℕ → Tests P p q,
    Tendsto (fun i => embed g h p q (a i)) atTop (𝓝 u) ∧
    Tendsto (fun i => embed g h p (q+1) (testD P p q (a i))) atTop (𝓝 v)

theorem ApproximatePair.equation {u : L2Forms g h p q} {v : L2Forms g h p (q+1)}
    (a : ApproximatePair g h u v) :
    P.currentDbar ⊤ p q (asDistribution g h p q u) = asDistribution g h p (q+1) v := by
  obtain ⟨t,ht,hd⟩ := a
  apply distribution_minimal
  let R := dolbeaultPair g h p q
  change toLp 2 (u,v) ∈ closure (Set.range R.testGraph)
  apply mem_closure_of_tendsto (((prodContinuousLinearEquiv 2 ℂ (L2Forms g h p q)
    (L2Forms g h p (q+1))).symm.continuous.tendsto (u,v)).comp (ht.prodMk_nhds hd))
  exact Eventually.of_forall fun i => ⟨t i,rfl⟩

theorem approximate_complete (cpl : g.Complete) {u : L2Forms g h p q}
    {v : L2Forms g h p (q+1)} (d : (u,v) ∈ (Hodge.dolbeault g h p q).graph) :
    ApproximatePair g h u v :=
  (dolbeaultPair g h p q).approximate
    ((chern_graph (antiholomorphic g h p q) cpl u v).mp d)

variable {m : Fundamental.Metric b}

theorem smaller_solution (d : HodgeVolume.Dominates m g) (w : Tests P 0 (q+1))
    {u : L2Forms m h 0 q} (a : ApproximatePair m h u (embed m h 0 (q+1) w)) :
    ∃ y : L2Forms g h 0 q, ApproximatePair g h y (embed g h 0 (q+1) w) := by
  obtain ⟨t,h₁,h₂⟩ := a
  have hc : CauchySeq fun i => embed g h 0 q (t i) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,r⟩ := Metric.cauchySeq_iff.mp h₁.cauchySeq ε hε
    exact ⟨N,fun i hi j hj => (bottom_dist g m h d _ _).trans_lt (r i hi j hj)⟩
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y,t,hy,?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at h₂ ⊢
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => bottom_dist g m h d _ _) h₂

theorem minimal_solution [PreconnectedSpace X] (d : HodgeVolume.Dominates m g)
    (cpl : m.Complete) (kg : m.Kahler) (r : BoundedTrace m) (s : n = q+2)
    (e : q+1 ≤ n) (w : PatchWeight m e χ)
    (v : (ℒ).Form ⊤ 0 1) (k : v ∈ compactA ℒ b 0 1) (a : (ℒ).dbar ⊤ 0 1 v = 0) :
    ∃ u : L2Forms g 𝕙 0 0, ApproximatePair g 𝕙 u (embed g 𝕙 0 1 (asTest v k)) := by
  obtain ⟨u,hv,_⟩ := primitive_distribution m cpl kg r s e w v k a
  exact smaller_solution g d (asTest v k) (approximate_complete m cpl hv)

end ANNS.ChapterIII.Ohsawa.Hartogs
