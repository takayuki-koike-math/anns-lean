module

public import ANNS.ChapterIII.OhsawaExtendedPair

/-! # ANNS III.2.192. Essential supports on both sides of the open inclusion. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2540000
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

theorem ExtendedField.ambient {u : L2Forms g₀ h₀ 0 q} {w : L2Forms g 𝕙 0 q}
    (h : ExtendedField g u w) {K : Set X}
    (k : ∀ᵐ y ∂dV g₀, y.val ∉ K → sectionOf g₀ h₀ u y = 0) :
    ∀ᵐ x ∂dV g, x ∉ K → sectionOf g 𝕙 w x = 0 := by
  have r : ∀ᵐ x ∂(dV g).restrict (Ω : Set X), x ∉ K → sectionOf g 𝕙 w x = 0 := by
    apply (open_ae g).mpr
    filter_upwards [k,h.eq] with y hy he nh
    apply norm_eq_zero.mp
    rw [he,hy nh,norm_zero]
  filter_upwards [h.off,(ae_restrict_iff' Ω.isOpen.measurableSet).mp r] with x hx hx' nh
  by_cases m : x ∈ Ω
  · exact hx' m nh
  exact hx m

theorem ExtendedField.interior {u : L2Forms g₀ h₀ 0 q} {w : L2Forms g 𝕙 0 q}
    (h : ExtendedField g u w) {K : Set X}
    (k : ∀ᵐ x ∂dV g, x ∉ K → sectionOf g 𝕙 w x = 0) :
    ∀ᵐ y ∂dV g₀, y.val ∉ K → sectionOf g₀ h₀ u y = 0 := by
  filter_upwards [open_ae_in g (Ω := Ω) k,h.eq] with y hy he nh
  apply norm_eq_zero.mp
  rw [← he,hy nh,norm_zero]

theorem ExtendedField.support_test {t : Tests ℒΩ 0 q} {w : L2Forms g 𝕙 0 q}
    (h : ExtendedField g (embed g₀ h₀ 0 q t) w) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ Ω ∧
      ∀ᵐ x ∂dV g, x ∉ K → sectionOf g 𝕙 w x = 0 := by
  obtain ⟨S,c,s⟩ := test_compact t
  refine ⟨Subtype.val '' S,c.image continuous_subtypeVal,?_,h.ambient g ?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  filter_upwards [sectionOf_test g₀ h₀ t] with y hy hn
  exact hy.trans (Nadel.atFibre_off g₀ h₀ s (fun m => hn ⟨y,m,rfl⟩))

end ANNS.ChapterIII.Ohsawa.Hartogs

