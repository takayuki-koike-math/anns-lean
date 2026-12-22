module

public import ANNS.ChapterIII.OhsawaZeroNorm

/-! # ANNS III.2.192. Zero extension of convergent sequences in the ambient metric. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2490000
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

structure ExtendedField
    (u : L2Forms (openMetric g Ω) (Ohsawa.flatLine (𝒪ₚ b Ω)) 0 q) 
    (w : L2Forms g 𝕙 0 q) : Prop where
  eq : ∀ᵐ y ∂dV g₀, ‖sectionOf g 𝕙 w y.val‖ = ‖sectionOf g₀ h₀ u y‖
  off : ∀ᵐ x ∂dV g, x ∉ Ω → sectionOf g 𝕙 w x = 0

theorem extend_limit {u : L2Forms g₀ h₀ 0 q}
    (h : ∀ i j, ExtendedNorm g (α i - α j) (β i - β j))
    (r : Tendsto (fun i => embed g₀ h₀ 0 q (α i)) atTop (𝓝 u)) :
    ∃ w, Tendsto (fun i => embed g 𝕙 0 q (β i)) atTop (𝓝 w) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,d⟩ := Metric.cauchySeq_iff.mp r.cauchySeq ε hε
  refine ⟨N,fun i hi j hj => ?_⟩
  rw [dist_eq_norm,← map_sub,(h i j).norm g,map_sub (embed g₀ h₀ 0 q) (α i) (α j),← dist_eq_norm]
  exact d i hi j hj

theorem extend_field {u : L2Forms g₀ h₀ 0 q} {w : L2Forms g 𝕙 0 q}
    (h : ∀ i, ExtendedNorm g (α i) (β i))
    (r : Tendsto (fun i => embed g₀ h₀ 0 q (α i)) atTop (𝓝 u))
    (s : Tendsto (fun i => embed g 𝕙 0 q (β i)) atTop (𝓝 w)) :
    ExtendedField g u w := by
  obtain ⟨σ,hs,d⟩ := subsequence_ae g 𝕙 s (sectionOf_rep g 𝕙 w)
  obtain ⟨τ,ht,c⟩ := subsequence_ae g₀ h₀ (a := fun i => α (σ i))
    (r.comp hs.tendsto_atTop) (sectionOf_rep g₀ h₀ u)
  constructor
  · filter_upwards [open_ae_in g (Ω := Ω) d,c] with y hy h'y
    refine tendsto_nhds_unique (hy.norm.comp ht.tendsto_atTop) ?_
    simpa only [Function.comp_def,fun i => (h i).eq y] using h'y.norm
  filter_upwards [d] with x hx h'x
  refine tendsto_nhds_unique hx ?_
  simp only [fun i => (h i).off x h'x]
  exact tendsto_const_nhds

end ANNS.ChapterIII.Ohsawa.Hartogs

