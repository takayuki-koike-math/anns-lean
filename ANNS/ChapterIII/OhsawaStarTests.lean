module

public import ANNS.ChapterIII.OhsawaHarmonicMass

/-! # ANNS III.2.192. Complex linear Hodge star on the test core, isometric in every line metric. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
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

variable {i j : ℕ}

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem point_star (h : P.Metric) (u v : P.MixedForm ⊤) (x : X) :
    point g h (starE g P ⊤ u) (starE g P ⊤ v) x = point g h u v x := by
  obtain ⟨a,ha⟩ := Hodge.inside P (U := ⊤) (show x ∈ (⊤ : Opens X) from trivial)
  let z : a.val.domain := ⟨_,a.val.to_domain ha⟩
  rw [point_chart g h _ _ a ha,point_chart g h _ _ a ha]
  change pointPair g h _ _ a z = pointPair g h _ _ a z
  unfold pointPair starE
  rw [symbol_values,symbol_values]
  simp only [fiber,Function.comp_apply,Natural.star,metric_isometry
    ((a.val.baseMetric g).pos _ z.property)]

def starTest (P : Presentation A V 1) (p q : ℕ) (e : n-q = i) (f : n-p = j) :
    Tests P p q →ₗ[ℂ] Tests P i j :=
  ((starE g P ⊤).comp (tests P p q).subtype).codRestrict _ fun v => by
    obtain ⟨K,hK,w⟩ := test_compact v
    refine ⟨?_,K,hK,Supported.symbol g w Natural.star⟩
    rw [← e,← f]
    exact star_type g (test_degree v)

omit [T2Space X] in
theorem star_l2 (h : P.Metric) (v : P.MixedForm ⊤) :
    l2Norm g h (starE g P ⊤ v) = l2Norm g h v := by
  simp only [l2Norm,l2,point_star]

theorem star_embed (h : P.Metric) (e : n-q = i) (f : n-p = j) (v : Tests P p q) :
    ‖embed g h i j (starTest g P p q e f v)‖ = ‖embed g h p q v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [embed_norm_sq,embed_norm_sq]
  exact congrArg (fun t : ℝ => t ^ 2) (star_l2 g h v.val)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem star_fibre (h : P.Metric) (e : n-q = i) (f : n-p = j) (v : Tests P p q) (x : X) :
    ‖atFibre g h i j x (starTest g P p q e f v)‖ = ‖atFibre g h p q x v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [atFibre_norm_sq,atFibre_norm_sq]
  exact congrArg Complex.re (point_star g h v.val v.val x)

end ANNS.ChapterIII.Ohsawa.Hartogs


