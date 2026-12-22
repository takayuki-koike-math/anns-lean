module

public import ANNSUedaBridge.LogarithmicExact

/-! # ANNS IV.6.10. The normalized logarithmic cocycle of a system trivial to order n. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient
namespace Logarithmic
variable {m n : ℕ} {U : Opens C} {a : ∀ p : U, Stalk p.val.val} {I : Type} {T : I → Opens C}

variable {p : C}

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem jet_vanish {u : AnalyticGerm.Star p.val} :
    jet p n u = 0 ↔ u.toMul.val - 1 ∈ ideal C p.val ^ (n+1) := by
  constructor
  · intro e
    exact Ideal.Quotient.eq.mp ((congrArg (fun v : JetUnit p n => v.toMul.val) e).trans
      (map_one (FormalCoefficient.quotient p n)).symm)
  intro h
  exact Additive.toMul.injective (Units.ext
    ((Ideal.Quotient.eq.mpr h).trans (map_one (FormalCoefficient.quotient p n))))

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem eval_zero {t : Stalk p.val} (h : t ∈ ideal C p.val ^ (n+1)) :
    AnalyticGerm.eval p.val t = 0 :=
  Line.GlobalJet.value_zero (p := p) (Ideal.pow_le_self (Nat.succ_ne_zero _) h)

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem based {u : AnalyticGerm.Star p.val} (h : jet p n u = 0) : Based u := by
  unfold Based
  have he := eval_zero (jet_vanish.mp h)
  rwa [map_sub,map_one,sub_eq_zero] at he

variable (g : Cycle (along C) T)

def FlatAt (n : ℕ) (g : Cycle (along C) T) :=
  ∀ i j p (hi : p ∈ T i) (hj : p ∈ T j), jet p n (g.val i j p hi hj) = 0

def logCycle (h : FlatAt n g) : Cycle (power C n) T where
  total := g.total
  val i j _ hi hj := logarithm _ (based (h i j _ hi hj))
  regular i j := power_iff.mpr
    ⟨regular_logarithm (g.regular i j) (fun p => based (h i j _ p.property.1 p.property.2)),
     fun p => logarithm_mem _ (jet_vanish.mp (h i j _ p.property.1 p.property.2))⟩
  add i j k p hi hj hk := by
    apply injective_zero
    · rw [map_add,logarithm_eval,logarithm_eval,add_zero]
    · exact logarithm_eval _ _
    rw [map_add,exponential_logarithm,exponential_logarithm,exponential_logarithm,g.add]

theorem log_value (h : FlatAt n g) (i j : I) (p : C) (hi : p ∈ T i) (hj : p ∈ T j) :
    exponential p.val ((logCycle g h).val i j p hi hj) = g.val i j p hi hj :=
  exponential_logarithm _ (based (h i j p hi hj))

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
