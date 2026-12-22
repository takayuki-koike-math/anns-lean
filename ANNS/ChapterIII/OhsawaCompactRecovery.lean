module

public import ANNS.ChapterIII.OhsawaAmbient

/-! # ANNS III.2.192. Compact support on the original open set from ambient vanishing. -/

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

theorem ExtendedField.compact_of_part {u : L2Forms g₀ h₀ 0 q} {w : L2Forms g 𝕙 0 q}
    (h : ExtendedField g u w) {K : Set X} (c : IsCompact K) (i : K ⊆ Ω)
    (o : ∀ U : Opens X, Disjoint (U : Set X) K → part U (asDistribution g 𝕙 0 q w) = 0) :
    asDistribution g₀ h₀ 0 q u ∈ compactK ℒΩ (𝒪ₚ b Ω) 0 q := by
  let T : Opens X := ⟨Kᶜ,c.isClosed.isOpen_compl⟩
  have a : ∀ᵐ x ∂dV g, x ∉ K → sectionOf g 𝕙 w x = 0 := by
    apply (ae_restrict_iff' T.isOpen.measurableSet).mp
    exact ae_of_current_zero g (o T disjoint_compl_left)
  have j : IsCompact ((Subtype.val : Ω → X) ⁻¹' K) := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rwa [image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
  let L : Compacts ↥Ω := ⟨_,j⟩
  let U : Opens ↥Ω := ⟨(L : Set ↥Ω)ᶜ,j.isClosed.isOpen_compl⟩
  refine (compactK_iff (𝒪ₚ b Ω) _).mpr ⟨L,?_⟩
  apply current_zero_of_ae g₀
  apply (ae_restrict_iff' U.isOpen.measurableSet).mpr
  exact h.interior g a

end ANNS.ChapterIII.Ohsawa.Hartogs
