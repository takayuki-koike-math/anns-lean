module

public import ANNS.ChapterIII.OhsawaExtendedSupport
public import ANNS.ChapterIII.NadelFieldUnique

/-! # ANNS III.2.192. Vanishing of an L² current forces vanishing of the field on an open set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2420000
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

variable [T2Space X]
open DisplayProbe LocalDolbeault Positivity TensorProduct
variable {U T : Opens X} {u v : L2Forms g h p q}
variable {f w : ∀ x, Fibre g h p q x}

theorem field_regular (r : Represents g h u f) : RegularCoefficients g h f :=
  ⟨r.testable g h,fun d i _ hc hk => r.coefficient_L2 g h d i hc hk,
    fun d i => r.coefficient_L1 g h d i⟩

theorem field_describes (r : Represents g h u f) (U : Opens X) :
    Nadel.Describes g h (P.restrictCurrent p q (show U ≤ ⊤ from le_top)
      (asDistribution g h p q u)) f := by
  intro d hd i
  change readCoeff i.2.1 i.2.2 (l2Column g h ⟨d,le_top⟩ u i.1) = _
  rw [l2Column,Bidegree.read_write,coordinateDistr_apply g h _ _ r]

theorem field_zero (p q : ℕ) :
    Represents g h (0 : L2Forms g h p q) (fun _ => 0) := by
  simpa only [map_zero] using represents_test g h (0 : Tests P p q)

theorem zero_describes (p q : ℕ) (U : Opens X) :
    Nadel.Describes g h (0 : P.CurrentForm U p q) (fun _ => 0) := by
  simpa only [map_zero] using field_describes g (field_zero (h := h) g p q) U

theorem ae_of_current_zero
    (d : P.restrictCurrent p q (show U ≤ ⊤ from le_top)
      (asDistribution g h p q u) = 0) :
    ∀ᵐ x ∂(dV g).restrict (U : Set X), sectionOf g h u x = 0 := by
  have r := sectionOf_rep g h u
  have t := field_describes g r U
  rw [d] at t
  exact Nadel.describes_unique g h (field_regular g r) (field_regular g (field_zero g p q))
    t (zero_describes g p q U)

end ANNS.ChapterIII.Ohsawa.Hartogs
