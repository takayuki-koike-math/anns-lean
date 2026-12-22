module

public import ANNSUedaBridge.LogarithmicAlpha
public import ANNSUedaBridge.PicFinite

/-! # ANNS IV.6.10. Exactness at the analytic Picard group. -/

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

theorem flat_zero (c : Cycle (along C) T) (h : FlatAt n c) :
    finiteMap C n c.cohomology = 0 := by
  let b := c.transform (jetUnits C n) (fun p => jet p n) (jet_regular n)
  have e : finiteMap C n c.cohomology = b.cohomology :=
    (c.transformed (jetUnits C n) (fun p => jet p n) (jet_regular n)).symm
  rw [e]
  apply b.zero_iff.mpr
  refine ⟨fun _ => 0,?_⟩
  intro i j p hi hj
  change jet p n (c.val i j p hi hj) = 0 - 0
  rw [h i j p hi hj, sub_zero]

theorem finite_zero (x : (along C).HOne) :
    finiteMap C n x = 0 ↔ ∃ ξ,alphaH C n ξ = x := by
  constructor
  · intro h
    obtain ⟨I,T,c,rfl⟩ := Cycle.represents (P := along C) x
    obtain ⟨V,g,e,hg⟩ := Coeff.adjust_to_kernel (P := along C) (Q := jetUnits C n)
      (fun p : C => jet p n) (jet_regular n) (lift_units C n) c h
    exact ⟨(logCycle g hg).cohomology,(alpha_log g hg).trans e⟩
  rintro ⟨ξ,rfl⟩
  obtain ⟨I,T,c,rfl⟩ := Cycle.represents (P := power C n) ξ
  rw [exponent_class]
  exact flat_zero _ (exponent_flat c)

theorem finite_exp_zero (x : (convergent C).HOne) (h : restriction C n x = 0) :
    finiteMap C n (expH C x) = 0 := by
  obtain ⟨y,rfl⟩ := (restriction_zero x).mp h
  exact (finite_zero (n := n) (expH C (includeH C n y))).mpr ⟨y,rfl⟩

theorem restriction_eq (n : ℕ) (L : Picard C) :
    (restrictionH C n L).toAdd = finiteMap C n (AnalyticPicard.toH C L).toAdd :=
  apply_composite (G := Picard C) (M := (along C).HOne) (N := (jetUnits C n).HOne)
    (AnalyticPicard.toH C) (finiteMap C n) L

theorem trivial_iff (L : Picard C) :
    restrictionH C n L = 1 ↔ ∃ ξ,alphaH C n ξ = (AnalyticPicard.toH C L).toAdd := by
  rw [← Multiplicative.toAdd.injective.eq_iff,restriction_eq,← finite_zero]
  rfl

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
