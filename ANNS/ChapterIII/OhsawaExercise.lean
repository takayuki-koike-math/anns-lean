module

public import ANNS.ChapterIII.OhsawaUniformEnd

/-! # ANNS III.2.193. Both parts on the constructed metric under the geometric hypotheses. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
variable {f : H n → ℝ} {z v : H n} {r a c : ℝ}
open Nemirovski
variable {Ω : Opens X} {ρ σ : X → ℝ} {y : X} {a : OpenPartialHomeomorph X (H n)}
local notation "∂₀" Ω:arg => frontier (Ω : Set X)
open Atlas Atlas.Pure
variable {j : OpenPartialHomeomorph X (H n)}
open Serre
local notation "𝒪ₚ" b:arg Ω:arg => Atlas.open_pure b Ω
variable {τ : ℝ}
open scoped Bundle InnerProductSpace
set_option synthInstance.maxSize 65536
open Bidegree.FiberHodge
variable {m : Fundamental.Metric b} {D : H n →ₗ[ℂ] ℂ}
open GraphCore HodgeVolume L2Existence MeasureTheory
variable [T2Space X] [SecondCountableTopology X]

omit [SecondCountableTopology X] in
theorem noncompact_domain (w : (∂₀ Ω).Nonempty) : NoncompactSpace ↥Ω := by
  refine ⟨fun h => ?_⟩
  have k : IsCompact (Ω : Set X) := by
    have u : IsCompact ((Subtype.val : Ω → X) '' (univ : Set Ω)) := h.image continuous_subtypeVal
    rwa [image_univ,Subtype.range_val] at u
  obtain ⟨x,u,i⟩ := w
  exact i (by rw [Ω.isOpen.interior_eq];exact k.isClosed.closure_subset u)

theorem Adjusted.bounded (d : Equation A Ω ρ)
    (k : IsCompact (closure (Ω : Set X))) (t : _root_.IsPreconnected (Ω : Set X))
    (w : (∂₀ Ω).Nonempty) (p : 1 ≤ n) {m : Fundamental.Metric (𝒪ₚ b Ω)}
    (u : Adjusted (openMetric g Ω) (profile ∘ inside Ω ρ) (height ∘ inside Ω ρ) τ m) :
    BoundedTrace m := by
  have : NoncompactSpace ↥Ω := noncompact_domain w
  have : PreconnectedSpace ↥Ω := isPreconnected_iff_preconnectedSpace.mp t
  exact exercise_2_193_i m p (d.end_trace g k u)

def TopEstimate [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X] : Prop :=
  ∀ i : ℕ, n = i+1 →
    ∃ C : ℝ, 0 < C ∧ ∀ v : L2Forms g (flatLine b) (i+1) (i+1),
      ∃ u : L2Forms g (flatLine b) (i+1) i,
        (u,v) ∈ (dolbeault g (flatLine b) (i+1) i).graph ∧ ‖u‖ ≤ C * ‖v‖

omit [SecondCountableTopology X] in
theorem top_estimate [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (hc : g.Complete) (kg : g.Kahler) (e : BoundedTrace g) : TopEstimate g :=
  fun _ s => exercise_2_193_ii g hc kg e s

theorem exercise_2_193 [SigmaCompactSpace ↥Ω] [MeasurableSpace ↥Ω] [BorelSpace ↥Ω]
    (kg : g.Kahler) (h : LeviBoundary b Ω) (k : IsCompact (closure (Ω : Set X)))
    (t : _root_.IsPreconnected (Ω : Set X)) (w : (∂₀ Ω).Nonempty) (p : 1 ≤ n) :
    ∃ m : Fundamental.Metric (𝒪ₚ b Ω), m.Complete ∧ m.Kahler ∧
      HodgeVolume.Dominates m (openMetric g Ω) ∧ BoundedTrace m ∧ TopEstimate m := by
  obtain ⟨ρ,d⟩ := h.smooth.normalized k
  obtain ⟨_,m,u⟩ := d.metric g kg h k
  have j := Adjusted.bounded g d k t w p u
  exact ⟨m,u.complete,u.kahler,u.dominates,j,top_estimate m u.complete u.kahler j⟩

end ANNS.ChapterIII.Ohsawa.Hartogs

