module

public import ANNSUedaBridge.JetClosedLimit

/-! # ANNS IV.2.28. The comparison (283) is a linear equivalence. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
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

def embed : (completed C).HOne →ₗ[ℂ] ProductSpace C :=
  LinearMap.pi fun n => (Panels.coordinates hr hc n).toLinearMap.comp (linearCoefficient C n)

theorem embed_apply (u : (completed C).HOne) (n : ℕ) :
    embed hr hc u n = Panels.coordinates hr hc n (coefficient C n u) := rfl

theorem embed_injective : Injective (embed hr hc) := by
  intro u v h
  exact coefficient_injective hr hc (funext fun n =>
    (Panels.coordinates hr hc n).injective (congrFun h n))

theorem embed_mem (u : (completed C).HOne) : embed hr hc u ∈ projective hr hc := by
  intro n
  rw [embed_apply,matrix_apply,transition_coefficient,embed_apply]

theorem projective_onto (v : projective hr hc) : ∃ u,embed hr hc u = v.val := by
  let a (n : ℕ) := (Panels.coordinates hr hc n).symm (v.val n)
  have h (n : ℕ) : Panels.coordinates hr hc n (a n) = v.val n :=
    (Panels.coordinates hr hc n).apply_symm_apply _
  have e (n : ℕ) : transition C (Nat.le_succ n) (a (n+1)) = a n := by
    apply (Panels.coordinates hr hc n).injective
    rw [← matrix_apply hr hc,h,h]
    exact v.property n
  obtain ⟨u,hu⟩ := coefficient_surjectivity hr hc a e
  exact ⟨u,funext fun n => by rw [embed_apply,hu,h]⟩

/-- The canonical comparison expressed in finite-dimensional coordinates. -/
def formula_283 : (completed C).HOne ≃ₗ[ℂ] projective hr hc :=
  LinearEquiv.ofBijective ((embed hr hc).codRestrict _ (embed_mem hr hc))
    ⟨fun _ _ he => embed_injective hr hc (congrArg Subtype.val he),fun y => by
      obtain ⟨x,e⟩ := projective_onto hr hc y
      exact ⟨x,Subtype.ext e⟩⟩

theorem formula_283_apply (u : (completed C).HOne) (n : ℕ) :
    (formula_283 hr hc u).val n = Panels.coordinates hr hc n (coefficient C n u) := rfl

end JetSystem
end
end ANNS.ChapterIV.JetTopology
