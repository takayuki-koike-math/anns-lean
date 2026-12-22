module

public import ANNS.ChapterIII.OhsawaReadSupport

/-! # ANNS III.2.192. Smoothness of the continuation by zero of a compact scalar test. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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

theorem scalar_from_center (b : A.Pure n)
    (d : ∀ x, ContDiffAt ℝ ∞ (f ∘ (b.coord x).symm) (b.coord x x)) :
    (ℒ).SmoothOn ⊤ f := by
  intro a z hz
  let x := a.val.e.symm z
  let c := b.coord x
  have hc : x ∈ c.source := b.mem x
  have e := a.val.admitted.transition (b.admitted x) (a.val.e.map_target hz.1) hc
  have t : AnalyticAt ℂ (c ∘ a.val.e.symm) (a.val.e (a.val.e.symm z)) := e.2
  rw [a.val.e.right_inv hz.1] at t
  have he : ContDiffAt ℝ ∞ (f ∘ c.symm) (c (a.val.e.symm z)) := d x
  apply ContDiffAt.contDiffWithinAt
  apply (he.comp z (t.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
  filter_upwards [(a.val.e.continuousAt_symm hz.1).tendsto.eventually
    (c.eventually_left_inverse hc)] with w hw
  exact congrArg f hw.symm

def outsideZero (Ω : Opens X) (u : Ω → ℂ) (x : X) :=
  if hx : x ∈ Ω then u ⟨x,hx⟩ else 0

theorem outsideZero_val (Ω : Opens X) (u : Ω → ℂ) (x : Ω) :
    outsideZero Ω u x.val = u x := dite_eq_left x.property

theorem extend_scalar (b : A.Pure n) {u : Ω → ℂ} {t : Tests ℒΩ 0 0}
    (h : Records t u) {S : Set Ω} (c : IsClosed (Subtype.val '' S : Set X))
    (a : Supported t.val S) : (ℒ).SmoothOn ⊤ (outsideZero Ω u) := by
  apply scalar_from_center b
  intro y
  by_cases hy : y ∈ Ω
  · let z : Ω := ⟨y,hy⟩
    have p := recorded_smooth h (𝒪ₚ b Ω) z
    rw [OnOpen.value b Ω] at p
    apply p.congr_of_eventuallyEq
    have e : (Ω : Set X).domRestrict (outsideZero Ω u) = u :=
      funext (outsideZero_val Ω u)
    have k := Nemirovski.restrict_near b Ω z (outsideZero Ω u)
    rw [e] at k
    exact k.symm
  have hy' : y ∈ (Subtype.val '' S : Set X)ᶜ := by
    rintro ⟨x,_,rfl⟩
    exact hy x.property
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [((b.coord y).tendsto_symm (b.mem y)).eventually
    (c.isOpen_compl.eventually_mem hy')] with z hz
  simp only [Function.comp_apply,outsideZero]
  split
  · next h₁ => exact recorded_off h a (fun r => hz ⟨⟨_,h₁⟩,r,rfl⟩)
  rfl

end ANNS.ChapterIII.Ohsawa.Hartogs


