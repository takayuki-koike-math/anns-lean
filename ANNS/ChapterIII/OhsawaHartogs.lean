module

public import ANNS.ChapterIII.OhsawaCompactSolve

/-! # ANNS III.2.192. Hartogs extension and connectedness of the boundary from the Levi conditions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2680000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)] {P : Presentation A V 1}
variable {b : A.Pure n} (g : Fundamental.Metric b) {h k : P.Metric}
variable {M c : ℝ}
variable {χ : X → ℝ}
local notation "L₀" => ProductBundle.bundle A 1
open Atlas Atlas.Pure

open Dolbeault
local notation "ℒ" => ScalarForms.line A
local notation "𝕙" => Ohsawa.flatLine b
open scoped Matrix
variable {K : Set X} {i j l : ℕ}
open ScalarForms (line)
open ScalarForms.Smooth (Sections coeff coeff_bar coeff_ext bar standard_metric)

open Serre
variable {Ω : Opens X}
local notation "𝒪ₚ" b:arg Ω:arg => Atlas.open_pure b Ω
local notation "∂₀" Ω:arg => frontier (Ω : Set X)
local notation "ℒΩ" => ScalarForms.line (A.openAtlas Ω)
local notation "g₀" => openMetric g Ω
local notation "h₀" => Ohsawa.flatLine (𝒪ₚ b Ω)


variable [T2Space X] [SecondCountableTopology X]

theorem primitives_from_boundary [SigmaCompactSpace ↥Ω]
    (kg : g.Kahler) (h : LeviBoundary b Ω) (s : PositivePoint b Ω)
    (c : IsCompact (closure (Ω : Set X))) (t : _root_.IsPreconnected (Ω : Set X))
    (p : 2 ≤ n) :
    CompactPrimitives (𝒪ₚ b Ω) := by
  let q := n-2
  have d : n = q+2 := by unfold q; omega
  obtain ⟨m,φ,v,k,j,r,w⟩ := geometry g kg h s c t (k := q+1) d
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : SigmaCompactSpace X := atlas_sigma b
  let : PreconnectedSpace ↥Ω := isPreconnected_iff_preconnectedSpace.mp t
  exact compact_solve g h.smooth c j v k r d _ w

theorem vanishing_2_192 [SigmaCompactSpace ↥Ω]
    (kg : g.Kahler) (h : LeviBoundary b Ω) (s : PositivePoint b Ω)
    (c : IsCompact (closure (Ω : Set X))) (t : _root_.IsPreconnected (Ω : Set X))
    (p : 2 ≤ n) :
    Subsingleton (Dolc ℒΩ (𝒪ₚ b Ω) 0 1) :=
  (compact_criterion (𝒪ₚ b Ω)).mp (primitives_from_boundary g kg h s c t p)

/-- Ohsawa's Hartogs extension theorem and connectedness of the boundary. -/
theorem theorem_2_192 (kg : g.Kahler) (h : LeviBoundary b Ω) (s : PositivePoint b Ω)
    (c : IsCompact (closure (Ω : Set X))) (t : _root_.IsPreconnected (Ω : Set X))
    (p : 2 ≤ n) :
    (∀ K : Set X, ∀ k : IsCompact K, K ⊆ Ω → NoCompactComponent Ω K → Extension A Ω k) ∧
      _root_.IsConnected (frontier (Ω : Set X)) := by
  let : SigmaCompactSpace ↥Ω := atlas_sigma (𝒪ₚ b Ω)
  have a := primitives_from_boundary g kg h s c t p
  obtain ⟨x,_,e,_⟩ := s
  exact extension_of_compact_primitives (b := b) a t c ⟨x,e.edge⟩

end ANNS.ChapterIII.Ohsawa.Hartogs
