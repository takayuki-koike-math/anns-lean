import ANNS.ChapterIII.OhsawaEstimate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Ohsawa
open scoped Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ}
local notation "L" => ProductBundle.bundle A 1
open LocalDolbeault DisplayProbe DisplayProbe.ChernPart
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
variable (g : Fundamental.Metric b) (hcpl : g.Complete) (hg : g.Kahler)
variable (d : A.RealCOn ∞ ψ univ) (ps : A.PshOn (Plane.ofReal ψ) univ)
local notation "hψ" => weightedMetric b d

include d in
example (x : X) : centralCurvature hψ b x = levi b ψ x := weighted_curvature b d x

include d ps in
example (x : X) : (levi b ψ x).PosSemidef := levi_nonneg b d ps x

example (v : Tests L n 1) : IsCompact (Ohsawa.support v) := compact_support v

include hcpl hg d ps in
example (v : Tests L n 1) (hv : testD L n 1 v = 0)
    (hc : 0 < c) (hp : ∀ x ∈ Ohsawa.support v, (levi b ψ x - (c : ℂ) • g.val x).PosSemidef) :
    ∃ a : L2Forms g hψ n 0,
      (L).currentDbar ⊤ n 0 (asDistribution g hψ n 0 a) = (L).embedForm ⊤ n 1 (testAsForm v) ∧
      ‖a‖ ^ 2 ≤ c⁻¹ * ‖embed g hψ n 1 v‖ ^ 2 := by
  obtain ⟨a,_,h⟩ := lemma_2_195 g hcpl hg d ps v hv hc hp
  exact ⟨a,h⟩

example {b : A.Pure 2} (g : Fundamental.Metric b) (e : g.Complete) (k : g.Kahler)
    (d : A.RealCOn ∞ ψ univ) (s : A.PshOn (Plane.ofReal ψ) univ)
    (v : Tests L 2 1) (hv : testD L 2 1 v = 0)
    (hc : 0 < c) (hp : ∀ x ∈ Ohsawa.support v, (levi b ψ x - (c : ℂ) • g.val x).PosSemidef) :
    ∃ a : L2Forms g (weightedMetric b d) 2 0,
      (a,embed g (weightedMetric b d) 2 1 v) ∈
        (Hodge.dolbeault g (weightedMetric b d) 2 0).graph ∧
      ‖a‖ ^ 2 ≤ c⁻¹ * ‖embed g (weightedMetric b d) 2 1 v‖ ^ 2 := by
  obtain ⟨a,h,_,t⟩ := lemma_2_195 g e k d s v hv hc hp
  exact ⟨a,h,t⟩

end ANNS.ChapterIII.Ohsawa
