module

public import ANNS.ChapterIII.OhsawaReadTest

/-! # ANNS III.2.192. Support and regularity of recorded scalar functions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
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

open Wirtinger
variable {f F : X → ℂ} {v : Tests (line A) 0 0}

theorem recorded_smooth (h : Records v f) (b : A.Pure n) (x : X) :
    ContDiffAt ℝ ∞ (f ∘ (b.coord x).symm) (b.coord x x) := by
  let a := Ohsawa.standard b x
  have h₁ := a.to_domain (Metric.center_mem ℒ b x)
  apply (scalar_smooth (Kazama.Potentials.readZero (testAsForm v) a le_top) h₁).congr_of_eventuallyEq
  filter_upwards [a.domain.isOpen.eventually_mem h₁] with z hz
  exact (Kazama.Potentials.Represents.read h a le_top hz).symm

theorem recorded_off (h : Records v f) (hv : Supported v.val K) (hx : x ∉ K) : f x = 0 := by
  obtain ⟨a,ha⟩ := (ℒ).displays_cover x
  let z : a.domain := ⟨_,a.to_domain ha⟩
  have ho : a.e.symm z ∉ K := by rwa [show a.e.symm z = x from a.e.left_inv (a.source ha)]
  have eq := congrFun (hv ⟨ScalarForms.standard a,le_top⟩ z ho) 0
  change Bidegree.evaluate a.domain (a.e x)
    (ScalarForms.Smooth.coeff a le_top (testAsForm v)) = 0 at eq
  rw [h a le_top x ha] at eq
  apply (Function.LeftInverse.injective (constant_unit a.dim))
  rw [eq,map_zero]

theorem supported_of_rep {w : Sections A ⊤ 0 0}
    (h : Kazama.Potentials.Represents w f) (c : IsClosed K) (o : ∀ x, x ∉ K → f x = 0) :
    Supported (mix w) K := by
  let U : Opens X := ⟨Kᶜ,c.isOpen_compl⟩
  suffices z : (ℒ).restrictForm 0 0 (show U ≤ ⊤ from le_top) w = 0 by
    simpa only [U,Opens.coe_mk,compl_compl] using (Dolbeault.restrict_iff w U).mp z
  refine (h.cut (T := U) le_top).unique ?_
  intro a ha x hx
  rw [map_zero,map_zero,o x (ha hx),map_zero]

end ANNS.ChapterIII.Ohsawa.Hartogs
