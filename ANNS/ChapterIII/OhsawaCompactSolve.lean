module

public import ANNS.ChapterIII.OhsawaSupport

/-! # ANNS III.2.192. Compactly supported primitives of closed (0,1) forms on the domain. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2380000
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
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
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
variable [SigmaCompactSpace ↥Ω]
local notation "ℒΩ" => ScalarForms.line (A.openAtlas Ω)
local notation "g₀" => openMetric g Ω
local notation "h₀" => Ohsawa.flatLine (𝒪ₚ b Ω)

variable [T2Space X]
variable {α : ℕ → Tests (line (A.openAtlas Ω)) 0 q} {β : ℕ → Tests (line A) 0 q}

variable {U T : Opens X}

theorem compact_through_minimal {u : L2Forms g₀ h₀ 0 0} {t : Tests ℒΩ 0 1}
    (h : SmoothBoundary A Ω) (c : IsCompact (closure (Ω : Set X)))
    (a : ApproximatePair g₀ h₀ u (embed g₀ h₀ 0 1 t)) :
    asDistribution g₀ h₀ 0 0 u ∈ compactK ℒΩ (𝒪ₚ b Ω) 0 0 := by
  obtain ⟨w,l,d⟩ := extend_solution g a
  obtain ⟨K,j,i,z⟩ := d.support g w h c
  exact l.compact_of_part g j i z

theorem compact_solve [PreconnectedSpace ↥Ω] (h : SmoothBoundary A Ω)
    (c : IsCompact (closure (Ω : Set X))) {m : Fundamental.Metric (𝒪ₚ b Ω)}
    (d : HodgeVolume.Dominates m g₀) (cpl : m.Complete) (kg : m.Kahler) (r : BoundedTrace m)
    (s : n = q+2) (e : q+1 ≤ n) {φ : Ω → ℝ} (w : PatchWeight m e φ) :
    CompactPrimitives (𝒪ₚ b Ω) := by
  intro v k a
  obtain ⟨u,y⟩ := minimal_solution g₀ d cpl kg r s e w v k a
  refine ⟨_,compact_through_minimal g h c y,?_⟩
  rw [y.equation g₀,asDistribution_test]
  rfl

end ANNS.ChapterIII.Ohsawa.Hartogs
