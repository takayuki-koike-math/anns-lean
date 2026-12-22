module

public import ANNS.ChapterIII.OhsawaZeroSmooth

/-! # ANNS III.2.192. Zero extension with support in the original open set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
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

variable [T2Space X]
variable {t s : Tests (line (A.openAtlas Ω)) 0 0} {u w : Tests (line A) 0 0}

def ZeroExt (t : Tests ℒΩ 0 0) (v : Tests ℒ 0 0) : Prop :=
  ∃ f : X → ℂ, Records t ((Ω : Set X).domRestrict f) ∧ Records v f ∧
    ∃ K : Set X, IsCompact K ∧ K ⊆ Ω ∧ Supported v.val K

theorem zero_extend (b : A.Pure n) (t : Tests ℒΩ 0 0) : ∃ v, ZeroExt t v := by
  obtain ⟨u,h⟩ := Kazama.Potentials.exists_rep (testAsForm t)
  obtain ⟨S,c,w⟩ := test_compact t
  let K : Set X := Subtype.val '' S
  have hc : IsCompact K := c.image continuous_subtypeVal
  have hK : K ⊆ Ω := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have sm := extend_scalar b h hc.isClosed w
  let F := Kazama.Potentials.asForm sm
  have r : Kazama.Potentials.Represents F (outsideZero Ω u) :=
    Kazama.Potentials.asForm_rep sm
  have ho : Supported (mix F) K := by
    apply supported_of_rep r hc.isClosed
    intro y hy
    unfold outsideZero
    split
    · next h₁ => exact recorded_off h w (fun m => hy ⟨⟨_,h₁⟩,m,rfl⟩)
    rfl
  have e : (Ω : Set X).domRestrict (outsideZero Ω u) = u := funext (outsideZero_val Ω u)
  exact ⟨⟨mix F,F.property.2,K,hc,ho⟩,outsideZero Ω u,by rw [e]; exact h,r,K,hc,hK,ho⟩

theorem ZeroExt.sub (a : ZeroExt t v) (d : ZeroExt s w) : ZeroExt (t-s) (v-w) := by
  obtain ⟨f,h,r,K,c,k,hK⟩ := a
  obtain ⟨F,i,l,S,p,j,hS⟩ := d
  refine ⟨fun x => f x - F x,h.sub i,r.sub l,K ∪ S,c.union p,union_subset k j,?_⟩
  apply supported_of_rep (r.sub l) (c.union p).isClosed
  intro x hx
  rw [recorded_off r hK (fun hs => hx (.inl hs)),recorded_off l hS (fun hs => hx (.inr hs)),sub_zero]

end ANNS.ChapterIII.Ohsawa.Hartogs


