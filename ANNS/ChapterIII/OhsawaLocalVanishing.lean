module

public import ANNS.ChapterIII.OhsawaFieldCurrent

/-! # ANNS III.2.192. Characterization of local vanishing of a regular current. -/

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

theorem current_zero_of_ae
    (a : ∀ᵐ x ∂(dV g).restrict (U : Set X), sectionOf g h u x = 0) :
    P.restrictCurrent p q (show U ≤ ⊤ from le_top) (asDistribution g h p q u) = 0 := by
  have r := sectionOf_rep g h u
  apply Nadel.describes_ext g h (field_describes g r U)
  intro d hd i
  rw [zero_describes g p q U d hd i]
  apply ContinuousLinearMap.ext
  intro ψ
  let e : P.Inside ⊤ := ⟨d,le_top⟩
  rw [(field_zero (h := h) g p q).coeffDistribution_apply g h e i,
    r.coeffDistribution_apply g h e i]
  apply integral_congr_ae
  have t := ae_in_display g d ((ae_restrict_iff' U.isOpen.measurableSet).mp a)
  filter_upwards [(ae_restrict_iff' d.domain.isOpen.measurableSet).mp t] with z hz
  by_cases m : z ∈ d.domain
  · have y := hz m (hd (d.from_domain m))
    rw [fieldCoeff_in g h e _ i ⟨z,m⟩,fieldCoeff_in g h e _ i ⟨z,m⟩,y]
  simp [fieldCoeff,e,m]

theorem current_zero_iff :
    P.restrictCurrent p q (show U ≤ ⊤ from le_top) (asDistribution g h p q u) = 0 ↔
      ∀ᵐ x ∂(dV g).restrict (U : Set X), sectionOf g h u x = 0 :=
  ⟨ae_of_current_zero g,current_zero_of_ae g⟩

end ANNS.ChapterIII.Ohsawa.Hartogs
