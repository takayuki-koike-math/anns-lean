module

public import ANNS.ChapterIII.OhsawaCompactRecovery
public import ANNS.ChapterIII.ManifoldIdentity
public import ANNS.ChapterIII.AtlasContractible

/-! # ANNS III.2.192. Every signed regular boundary point is approached from the open exterior. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2230000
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


variable {U W T : Opens X} {ρ : X → ℝ}
variable {s : (line A).CurrentForm ⊤ 0 0}
open Kazama.Potentials

theorem Signed.exterior (h : Signed A Ω ρ x) :
    x ∈ closure (closure (Ω : Set X))ᶜ := by
  rw [mem_closure_iff]
  intro S o m
  by_contra e
  have y : IsLocalMax ρ x := by
    filter_upwards [o.eventually_mem m,h.side,h.zero] with z hz a d
    change ρ z ≤ ρ x
    rw [h.value]
    by_cases p : z ∈ Ω
    · exact (a.mp p).le
    have c : z ∈ closure (Ω : Set X) := by
      by_contra n
      exact e ⟨z,hz,n⟩
    exact (d.mp ⟨c,fun v => p (interior_subset v)⟩).le
  obtain ⟨a,_,ha,r⟩ := h.regular
  have z : IsLocalMax ρ (a.e.symm (a.e x)) := by rwa [a.e.left_inv ha]
  exact r (z.comp_continuous (a.e.continuousAt_symm (a.e.map_source ha))).fderiv_eq_zero

end ANNS.ChapterIII.Ohsawa.Hartogs

