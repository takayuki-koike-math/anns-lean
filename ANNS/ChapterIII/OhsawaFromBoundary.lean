module

public import ANNS.ChapterIII.OhsawaExercise

/-! # ANNS III.2.193. Intrinsic version with the canonical Borel structure and no auxiliary geometric input. -/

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

omit [T2Space X] in
theorem atlas_sigma (b : A.Pure n) : SigmaCompactSpace X := by
  let := b.charted
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  infer_instance

def BorelEstimate : Prop :=
  let : SigmaCompactSpace X := atlas_sigma b
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  TopEstimate g

theorem from_boundary (kg : g.Kahler) (h : LeviBoundary b Ω)
    (k : IsCompact (closure (Ω : Set X))) (t : _root_.IsPreconnected (Ω : Set X))
    (w : (∂₀ Ω).Nonempty) (p : 1 ≤ n) :
    ∃ m : Fundamental.Metric (𝒪ₚ b Ω), m.Complete ∧ m.Kahler ∧
      HodgeVolume.Dominates m (openMetric g Ω) ∧ BoundedTrace m ∧ BorelEstimate m := by
  let : SigmaCompactSpace ↥Ω := atlas_sigma (𝒪ₚ b Ω)
  let : MeasurableSpace ↥Ω := borel ↥Ω
  let : BorelSpace ↥Ω := ⟨rfl⟩
  exact exercise_2_193 g kg h k t w p

theorem exercise_from_192 (kg : g.Kahler) (h : LeviBoundary b Ω) (s : PositivePoint b Ω)
    (k : IsCompact (closure (Ω : Set X))) (t : _root_.IsPreconnected (Ω : Set X))
    (p : 2 ≤ n) :
    ∃ m : Fundamental.Metric (𝒪ₚ b Ω), m.Complete ∧ m.Kahler ∧
      HodgeVolume.Dominates m (openMetric g Ω) ∧ BoundedTrace m ∧ BorelEstimate m := by
  obtain ⟨x,_,d,_⟩ := s
  exact from_boundary g kg h k t ⟨x,d.edge⟩ (by omega)

end ANNS.ChapterIII.Ohsawa.Hartogs
