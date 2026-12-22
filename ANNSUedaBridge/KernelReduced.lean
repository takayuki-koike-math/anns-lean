module

public import ANNSUedaBridge.KernelGlue

/-! # ANNS IV.6.11. The reduced restrictions of the frames agree. -/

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
set_option maxHeartbeats 180000
set_option Elab.async false
namespace Logarithmic
variable {m n : ℕ} {U : Opens C} {a : ∀ p : U, Stalk p.val.val} {I : Type} {T : I → Opens C}

variable {p : C}

open AnalyticPicard

open Line.GlobalJet

variable (c : Cycle (power C n) T) (b : ∀ i,(along C).group (T i))
    (hb : ∀ i j p (hi : p ∈ T i) (hj : p ∈ T j),
      (b i).val ⟨p,hi⟩ = (exponent c).val i j p hi hj + (b j).val ⟨p,hj⟩)

include hb in
theorem reduce_gluing :
    ∃ u : (jetUnits C 0).group ⊤, ∀ i p (hi : p ∈ T i),
      u.val ⟨p,trivial⟩ = jet p 0 ((b i).val ⟨p,hi⟩) := by
  let d (i : I) : (jetUnits C 0).group (T i) :=
    ⟨fun p => jet p.val 0 ((b i).val p),jet_regular 0 (b i).property⟩
  refine Coeff.glue_top (P := jetUnits C 0) c.total d ?_
  intro i j p hi hj
  have e : jet p 0 ((exponent c).val i j p hi hj) = 0 :=
    exponential_jet (Ideal.pow_le_pow_right (by omega : 0+1 ≤ n+1) (power_at c i j p hi hj))
  exact (congrArg (jet p 0) (hb i j p hi hj)).trans
    (((jet p 0).map_add _ _).trans (by rw [e,zero_add]))

include hb in
theorem reduce_value (hr : Rigid C) :
    ∃ u : (along C).group ⊤, ∀ i p (hi : p ∈ T i),
      AnalyticGerm.eval p.val (u.val ⟨p,trivial⟩).toMul.val =
      AnalyticGerm.eval p.val ((b i).val ⟨p,hi⟩).toMul.val := by
  obtain ⟨v,hv⟩ := reduce_gluing c b hb
  obtain ⟨u,hu⟩ := global_unit hr v
  refine ⟨u,fun i p hi => (hu p).trans ?_⟩
  rw [hv i p hi]
  rfl

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
