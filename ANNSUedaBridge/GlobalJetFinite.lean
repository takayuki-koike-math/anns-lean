module

public import ANNSUedaBridge.GlobalJetNorm

/-! # ANNS IV.6.7. Finiteness of functions by one scalar per component in each layer. -/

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

namespace Line.GlobalJet
variable {m n k : ℕ} {J : Type} {Ω : Set X}

variable [T2Space X] {A : System C J Ω} (hr : ReducedAnalyticCurve C)
  (hc : IsCompact C) (ha : A.Order 1)
include hr hc ha

theorem finite_layer (n : ℕ) : FiniteDimensional ℂ (layer C n) := by
  classical
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let : LocallyConnectedSpace C := (Normalization.normalizedCurve C hr).locallyConnectedSpace
  let r (u : ConnectedComponents C) := (ConnectedComponents.surjective_coe u).choose
  let i (p : C) := (mem_iUnion.mp (A.covers p.property)).choose
  have hi (p : C) : p.val ∈ A.domain (i p) := (mem_iUnion.mp (A.covers p.property)).choose_spec
  have h : interior C = ∅ :=
    reduced_curve_empty_interior C hr (Manuscript.surfaceCartanCore_from_anns X).cartier
      (Manuscript.surfaceCartanCore_from_anns X).reduced
  let f : layer C n →ₗ[ℂ] (ConnectedComponents C → ℂ) :=
    LinearMap.pi fun u => coeff A (r u) _ (hi (r u)) n h
  refine FiniteDimensional.of_injective (V₂ := ConnectedComponents C → ℂ) (f := f) ?_
  rw [injective_iff_map_eq_zero]
  intro s hs
  apply zero_of_size A s h ha
  intro p
  let u : ConnectedComponents C := p
  have he : r u ∈ connectedComponent p :=
    ConnectedComponents.coe_eq_coe'.mp (ConnectedComponents.surjective_coe u).choose_spec
  have e : leading A (r u) (i (r u)) (hi (r u)) s = 0 := congrFun hs u
  rw [(constant_size A s h hc hr ha).apply_eq_of_isPreconnected
    (isPreconnected_connectedComponent (x := p)) mem_connectedComponent he,
    size_eq A s h ha _ _ (hi (r u)),e,norm_zero]

/-- Degree-zero finiteness for all thickenings of this compact reduced curve.
We only need the unitary comparison at order one. -/
theorem finite (n : ℕ) : FiniteDimensional ℂ (Space C n) := by
  induction n with
  | zero =>
    have ht := Module.Finite.iff_fg.mp (finite_layer hr hc ha 0)
    rw [layer_zero] at ht
    exact ⟨ht⟩
  | succ n ih =>
    have ht := Module.Finite.iff_fg.mp (finite_layer hr hc ha (n+1))
    rw [layer_succ] at ht
    refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker (down C (Nat.le_succ n)) ?_ ?_⟩
    · exact IsNoetherian.noetherian _
    simpa only [top_inf_eq] using ht

end Line.GlobalJet

end
end ANNS.ChapterIV.SmoothCurve
