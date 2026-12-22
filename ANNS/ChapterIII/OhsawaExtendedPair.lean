module

public import ANNS.ChapterIII.OhsawaExtendedField

/-! # ANNS III.2.192. Zero extension of the minimal graph to the full manifold. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2560000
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

theorem extend_pair {u : L2Forms g₀ h₀ 0 0} {v : L2Forms g₀ h₀ 0 1}
    (a : ApproximatePair g₀ h₀ u v) :
    ∃ U : L2Forms g 𝕙 0 0, ∃ V : L2Forms g 𝕙 0 1,
      ExtendedField g u U ∧ ExtendedField g v V ∧ ApproximatePair g 𝕙 U V := by
  obtain ⟨t,ht,hd⟩ := a
  choose s e using fun i => zero_extend b (t i)
  obtain ⟨U,hU⟩ := extend_limit g (α := t) (β := s)
    (fun i j => ((e i).sub (e j)).value g) ht
  obtain ⟨V,hV⟩ := extend_limit g (α := fun i => testD ℒΩ 0 0 (t i))
    (β := fun i => testD ℒ 0 0 (s i))
    (fun i j => by
      rw [← map_sub (testD ℒΩ 0 0) (t i) (t j),← map_sub (testD ℒ 0 0) (s i) (s j)]
      exact ((e i).sub (e j)).derivative g) hd
  exact ⟨U,V,extend_field g (fun i => (e i).value g) ht hU,
    extend_field g (α := fun i => testD ℒΩ 0 0 (t i)) (β := fun i => testD ℒ 0 0 (s i))
      (fun i => (e i).derivative g) hd hV,s,hU,hV⟩

end ANNS.ChapterIII.Ohsawa.Hartogs
