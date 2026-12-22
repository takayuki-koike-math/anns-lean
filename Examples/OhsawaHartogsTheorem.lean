import ANNS.ChapterIII.OhsawaHartogsTheorem

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Ohsawa.Hartogs
open scoped Classical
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

example (kg : g.Kahler) (h : LeviBoundary b Ω) (s : PositivePoint b Ω)
    (c : IsCompact (closure (Ω : Set X))) (t : _root_.IsPreconnected (Ω : Set X))
    (p : 2 ≤ n)
    (k : IsCompact K) (i : K ⊆ Ω)
    (m : ∀ x ∈ (Ω : Set X) \ K, ¬ IsCompact (closure
      ((Subtype.val : ↥Ω → X) ⁻¹' connectedComponentIn ((Ω : Set X) \ K) x)))
    (f : A.Ring (punctured Ω k)) :
    ∃! u : A.Ring Ω, ∀ z : punctured Ω k, u.val ⟨z.val,z.property.1⟩ = f.val z :=
  (theorem_2_192 g kg h s c t p).1 K k i m f

example (kg : g.Kahler) (h : LeviBoundary b Ω) (s : PositivePoint b Ω)
    (c : IsCompact (closure (Ω : Set X))) (t : _root_.IsPreconnected (Ω : Set X))
    (p : 2 ≤ n) :
    _root_.IsConnected (frontier (Ω : Set X)) :=
  (theorem_2_192 g kg h s c t p).2

example [SigmaCompactSpace ↥Ω] (kg : g.Kahler) (h : LeviBoundary b Ω) (s : PositivePoint b Ω)
    (c : IsCompact (closure (Ω : Set X))) (t : _root_.IsPreconnected (Ω : Set X))
    (p : 2 ≤ n) :
    Subsingleton (Dolc ℒΩ (𝒪ₚ b Ω) 0 1) :=
  vanishing_2_192 g kg h s c t p

example (kg : g.Kahler) (h : LeviBoundary b Ω) (s : PositivePoint b Ω)
    (c : IsCompact (closure (Ω : Set X))) (t : _root_.IsPreconnected (Ω : Set X))
    (p : 2 ≤ n) :
    ∃ m : Fundamental.Metric (𝒪ₚ b Ω), m.Complete ∧ m.Kahler ∧
      HodgeVolume.Dominates m g₀ ∧ BoundedTrace m ∧ BorelEstimate m :=
  exercise_from_192 g kg h s c t p

end ANNS.ChapterIII.Ohsawa.Hartogs
