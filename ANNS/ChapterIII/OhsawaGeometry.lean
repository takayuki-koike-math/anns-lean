module

public import ANNS.ChapterIII.OhsawaPatchWeight

/-! # ANNS III.2.192. Simultaneous top estimate and bounded curvature perturbation for the same metric. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2460000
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
variable {w : H n} {s : H 2}
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open QConvexity.Flatten
local notation "L₀" => ProductBundle.bundle A 1
variable {k : ℕ} {χ : X → ℝ}

theorem geometry [T2Space X] [SecondCountableTopology X]
    (kg : g.Kahler) (h : LeviBoundary b Ω) (s : PositivePoint b Ω)
    (c : IsCompact (closure (Ω : Set X))) (t : _root_.IsPreconnected (Ω : Set X))
    (a : n = k+1) :
    ∃ (m : Fundamental.Metric (𝒪ₚ b Ω)) (χ : Ω → ℝ),
      m.Complete ∧ m.Kahler ∧ HodgeVolume.Dominates m (openMetric g Ω) ∧
      BoundedTrace m ∧ PatchWeight m (show k ≤ n by omega) χ := by
  obtain ⟨ρ,d⟩ := h.smooth.normalized c
  obtain ⟨τ,m,u⟩ := d.metric g kg h c
  obtain ⟨r,w⟩ := d.perturb g c s τ
  obtain ⟨x,_,e,_⟩ := s
  exact ⟨m,_,u.complete,u.kahler,u.dominates,
    Adjusted.bounded g d c t ⟨x,e.edge⟩ (by omega) u,
    u.weight (openMetric g Ω) (d.profile_smooth b) w _ a⟩

theorem geometric_estimates [T2Space X] [SecondCountableTopology X]
    (kg : g.Kahler) (h : LeviBoundary b Ω) (s : PositivePoint b Ω)
    (c : IsCompact (closure (Ω : Set X))) (t : _root_.IsPreconnected (Ω : Set X))
    (a : n = k+1) :
    ∃ (m : Fundamental.Metric (𝒪ₚ b Ω)) (χ : Ω → ℝ),
      m.Complete ∧ m.Kahler ∧ HodgeVolume.Dominates m (openMetric g Ω) ∧
      BorelEstimate m ∧ PatchWeight m (show k ≤ n by omega) χ := by
  obtain ⟨m,χ,l,p,q,r,v⟩ := geometry g kg h s c t a
  let : SigmaCompactSpace ↥Ω := atlas_sigma (𝒪ₚ b Ω)
  let : MeasurableSpace ↥Ω := borel ↥Ω
  let : BorelSpace ↥Ω := ⟨rfl⟩
  exact ⟨m,χ,l,p,q,top_estimate m l p r,v⟩

end ANNS.ChapterIII.Ohsawa.Hartogs
