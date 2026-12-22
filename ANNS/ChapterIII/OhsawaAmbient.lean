module

public import ANNS.ChapterIII.OhsawaLocalVanishing

/-! # ANNS III.2.192. The extended solution is closed off the support of the data. -/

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

abbrev part (U : Opens X) (s : P.CurrentForm ⊤ p q) :=
  P.restrictCurrent p q (show U ≤ ⊤ from le_top) s

/-- The extended current is holomorphic off a compact subset of Ω,
    and vanishes on every open set disjoint from Ω. -/
def OutsideEquations (Ω : Opens X) (s : (ℒ).CurrentForm ⊤ 0 0) : Prop :=
  (∃ K : Set X, IsCompact K ∧ K ⊆ Ω ∧
    ∀ U : Opens X, Disjoint (U : Set X) K → (ℒ).currentDbar U 0 0 (part U s) = 0) ∧
  ∀ U : Opens X, Disjoint (U : Set X) (Ω : Set X) → part U s = 0

omit [SigmaCompactSpace ↥Ω] in
theorem off_current {u : L2Forms g h p q} {K : Set X}
    (e : ∀ᵐ x ∂dV g, x ∉ K → sectionOf g h u x = 0)
    (d : Disjoint (U : Set X) K) : part U (asDistribution g h p q u) = 0 := by
  apply current_zero_of_ae g
  apply (ae_restrict_iff' U.isOpen.measurableSet).mpr
  filter_upwards [e] with x hx hy
  exact hx (disjoint_left.mp d hy)

theorem extend_solution {u : L2Forms g₀ h₀ 0 0} {t : Tests ℒΩ 0 1}
    (a : ApproximatePair g₀ h₀ u (embed g₀ h₀ 0 1 t)) :
    ∃ w : L2Forms g 𝕙 0 0, ExtendedField g u w ∧
      OutsideEquations Ω (asDistribution g 𝕙 0 0 w) := by
  obtain ⟨w,z,h,k,d⟩ := extend_pair g a
  obtain ⟨K,c,i,m⟩ := k.support_test g
  refine ⟨w,h,⟨K,c,i,fun U e => ?_⟩,fun U e => off_current g h.off e⟩
  unfold part
  rw [← currentDbar_restrict,d.equation g]
  exact off_current g m e

end ANNS.ChapterIII.Ohsawa.Hartogs
