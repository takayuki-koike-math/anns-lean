import ANNS.ChapterIII.OhsawaHartogsEstimates

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Ohsawa.Hartogs
open scoped Classical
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

example (kg : g.Kahler) (h : LeviBoundary b Ω) (s : PositivePoint b Ω)
    (k : IsCompact (closure (Ω : Set X))) (t : _root_.IsPreconnected (Ω : Set X)) (p : 2 ≤ n) :
    ∃ m : Fundamental.Metric (Atlas.open_pure b Ω), m.Complete ∧ m.Kahler ∧
      HodgeVolume.Dominates m (openMetric g Ω) ∧ BoundedTrace m ∧ BorelEstimate m :=
  exercise_from_192 g kg h s k t p

example [SigmaCompactSpace ↥Ω] [MeasurableSpace ↥Ω] [BorelSpace ↥Ω] {i : ℕ}
    (kg : g.Kahler) (h : LeviBoundary b Ω) (k : IsCompact (closure (Ω : Set X)))
    (t : _root_.IsPreconnected (Ω : Set X)) (w : (frontier (Ω : Set X)).Nonempty)
    (p : n = i+1) :
    ∃ m : Fundamental.Metric (Atlas.open_pure b Ω),
      m.Complete ∧ m.Kahler ∧ BoundedTrace m ∧
        ∃ C : ℝ, 0 < C ∧ ∀ v : L2Forms m (flatLine (Atlas.open_pure b Ω)) (i+1) (i+1),
          ∃ u : L2Forms m (flatLine (Atlas.open_pure b Ω)) (i+1) i,
            (u,v) ∈ (dolbeault m (flatLine (Atlas.open_pure b Ω)) (i+1) i).graph ∧
            ‖u‖ ≤ C * ‖v‖ := by
  obtain ⟨m,j,l,_,u,e⟩ := exercise_2_193 g kg h k t w (by omega)
  exact ⟨m,j,l,u,e i p⟩


end ANNS.ChapterIII.Ohsawa.Hartogs
