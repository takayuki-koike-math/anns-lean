module

public import ANNS.ChapterIII.OhsawaCurrentIdentity

/-! # ANNS III.2.192. An exterior zero propagates across each boundary point. -/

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

theorem OutsideEquations.boundary [T2Space X] (h : OutsideEquations Ω s)
    (a : SmoothBoundary A Ω) (e : x ∈ ∂₀ Ω) :
    ∃ U : Opens X, x ∈ U ∧ part U s = 0 := by
  obtain ⟨⟨K,c,i,k⟩,z⟩ := h
  obtain ⟨ρ,r⟩ := a x e
  have m : x ∈ Kᶜ := by
    intro j
    exact e.2 (mem_interior_iff_mem_nhds.mpr (Ω.isOpen.mem_nhds (i j)))
  let _ := A.locally_path_connected
  let U : Opens X := ⟨connectedComponentIn Kᶜ x,c.isClosed.isOpen_compl.connectedComponentIn⟩
  have hx : x ∈ U := mem_connectedComponentIn m
  refine ⟨U,hx,?_⟩
  have hk : Disjoint (U : Set X) K := disjoint_left.mpr fun _ hz => connectedComponentIn_subset _ _ hz
  let W : Opens X := ⟨(closure (Ω : Set X))ᶜ,isClosed_closure.isOpen_compl⟩
  apply part_identity isPreconnected_connectedComponentIn (k U hk) (inf_le_left : U ⊓ W ≤ U)
  · exact mem_closure_iff.mp r.exterior _ U.isOpen hx
  apply z
  exact disjoint_left.mpr fun _ h q => h.2 (subset_closure q)

theorem OutsideEquations.near [T2Space X] (h : OutsideEquations Ω s)
    (a : SmoothBoundary A Ω) (e : x ∉ Ω) :
    ∃ U : Opens X, x ∈ U ∧ part U s = 0 := by
  by_cases c : x ∈ closure (Ω : Set X)
  · exact h.boundary a ⟨c,fun t => e (interior_subset t)⟩
  let U : Opens X := ⟨(closure (Ω : Set X))ᶜ,isClosed_closure.isOpen_compl⟩
  exact ⟨U,c,h.2 U (disjoint_left.mpr fun _ p q => p (subset_closure q))⟩

end ANNS.ChapterIII.Ohsawa.Hartogs
