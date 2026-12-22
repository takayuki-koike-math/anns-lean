module

public import ANNSUedaBridge.JetLimitIso
public import ANNSUedaBridge.TransportFrechet

/-! # ANNS IV.2.28. The projective Fréchet topology and continuity of the analytic-to-formal map. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
namespace JetSystem

variable {I : Type} {T : I → Opens C}

open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.SectionTopology
open Oka.Grauert
open scoped Center.Layer

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)

include hr hc

/-- The uniformity prescribed after (283), using its closed projective limit. -/
@[instance_reducible] def projectiveUniform : UniformSpace (completed C).HOne :=
  pulled (formula_283 hr hc)

theorem frechet :
    let _ := projectiveUniform hr hc
    IsUniformAddGroup (completed C).HOne ∧ PolynormableSpace ℂ (completed C).HOne ∧
      T2Space (completed C).HOne ∧ FirstCountableTopology (completed C).HOne ∧
      CompleteSpace (completed C).HOne := by
  let _ := projective_complete hr hc
  let _ : IsUniformAddGroup (projective hr hc) :=
    (projective hr hc).toAddSubgroup.isUniformAddGroup
  let _ : FirstCountableTopology (projective hr hc) :=
    IsInducing.firstCountableTopology (f:=(projective hr hc).subtype) .subtypeVal
  exact transport (formula_283 hr hc)

def tvs :
    let _ := projectiveUniform hr hc
    (completed C).HOne ≃L[ℂ] projective hr hc :=
  transportIso (formula_283 hr hc)

theorem tvs_apply (x : (completed C).HOne) (n : ℕ) :
    let _ := projectiveUniform hr hc
    (tvs hr hc x).val n = Panels.coordinates hr hc n (coefficient C n x) := rfl

theorem induced : let _ := projectiveUniform hr hc; IsInducing (embed hr hc) := by
  let _ := projectiveUniform hr hc
  exact IsInducing.subtypeVal.comp (tvs hr hc).toHomeomorph.isInducing

theorem rho_continuous :
    let _ := Families.natural C
    let _ := projectiveUniform hr hc
    Continuous (rhoHat C) := by
  let _ := Families.natural C
  let _ := projectiveUniform hr hc
  apply (induced hr hc).continuous_iff.mpr
  apply continuous_pi
  intro n
  have h := Families.continuous_matrix (id : Panels C → Panels C) hr hc n
  refine h.congr (fun u => ?_)
  exact congrArg (Panels.coordinates hr hc n) (coefficient_rhoHat u n).symm

end JetSystem
end
end ANNS.ChapterIV.JetTopology
