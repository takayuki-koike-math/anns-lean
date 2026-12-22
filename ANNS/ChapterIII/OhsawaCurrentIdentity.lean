module

public import ANNS.ChapterIII.OhsawaExterior
public import ANNS.ChapterIII.OhsawaCurrentEnds

/-! # ANNS III.2.192. Identity principle for a scalar distribution with vanishing derivative. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2210000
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

theorem zero_records (A : Atlas X) (U : Opens X) :
    Kazama.Potentials.Represents (0 : Sections A U 0 0) (fun _ => 0) := by
  intro a h x hx
  rw [map_zero,map_zero,map_zero]

theorem part_identity (m : _root_.IsPreconnected (U : Set X))
    (e : (ℒ).currentDbar U 0 0 (part U s) = 0)
    (i : T ≤ U) (a : (T : Set X).Nonempty) (z : part T s = 0) :
    part U s = 0 := by
  obtain ⟨v,⟨d,hv⟩,_⟩ := (ℒ).current_kernel_zero (part U s) e
  obtain ⟨f,h⟩ := hol_of_closed (v := v) d
  have t : Kazama.Potentials.cut i v = 0 := by
    apply (ℒ).embedForm_injective T 0 0
    rw [map_zero]
    change (ℒ).restrictCurrent 0 0 i ((ℒ).embedForm U 0 0 v) = 0
    rw [hv]
    exact z
  have he := h.cut i
  rw [t] at he
  have l := he.eqOn (zero_records A T)
  obtain ⟨x,hx⟩ := a
  have o : Atlas.extend f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [T.isOpen.eventually_mem hx] with y hy using l hy
  have r := Cartan.Boundary.Concavity.identity (A := A) (W := U)
    (fun _ hy => Atlas.extend_good f hy) (fun _ _ => Atlas.good_const 0) m (i hx) o
  have j : v = 0 := (h.congr r).unique (zero_records A U)
  rw [← hv,j,map_zero]

end ANNS.ChapterIII.Ohsawa.Hartogs
