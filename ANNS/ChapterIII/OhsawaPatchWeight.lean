module

public import ANNS.ChapterIII.OhsawaCutCurvature

/-! # ANNS III.2.192. A bounded potential with nonnegative (n−1)-curvature, positive on an open set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2460000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
variable {f : H n → ℝ} {z v : H n} {r a c : ℝ}
open Nemirovski
variable {Ω : Opens X} {ρ σ : X → ℝ} {y : X} {a : OpenPartialHomeomorph X (H n)}
local notation "∂₀" Ω:arg => frontier (Ω : Set X)
open Atlas Atlas.Pure
variable {j : OpenPartialHomeomorph X (H n)}
open Serre
local notation "𝒪ₚ" b:arg Ω:arg => Atlas.open_pure b Ω
variable {τ : ℝ}
open scoped Bundle InnerProductSpace
set_option synthInstance.maxSize 65536
open Bidegree.FiberHodge
variable {m : Fundamental.Metric b} {D : H n →ₗ[ℂ] ℂ}
variable {w : H n} {s : H 2}
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open QConvexity.Flatten
local notation "L₀" => ProductBundle.bundle A 1
variable {k : ℕ} {χ : X → ℝ}

structure PatchWeight (g : Fundamental.Metric b) (e : k ≤ n) (χ : X → ℝ) : Prop where
  smooth : A.RealCOn ∞ χ univ
  bounded : ∃ B : ℝ, ∀ x, 0 ≤ χ x ∧ χ x ≤ B
  nonneg : ∀ x, 0 ≤ gammaSum g (weightedMetric b smooth) e x
  positive : ∃ x, 0 < gammaSum g (weightedMetric b smooth) e x

theorem gamma_positive (d : A.RealCOn ∞ χ univ) (e : k ≤ n) (s : n = k+1)
    (p : HighSums (g.val x) (levi b χ x)) (i : 0 < χ x) :
    0 < gammaSum g (weightedMetric b (level_smooth d)) e x := by
  obtain ⟨r,t⟩ := weighted_frame g (level_smooth d) x
  rw [gammaSum,← t]
  exact (div_pos (first_pos i) (by norm_num : (0:ℝ)<4)).trans_le
    (high_sum r p (first_pos i) (level_lower b d x) s)

theorem patch_weight (d : A.RealCOn ∞ χ univ) (e : k ≤ n) (s : n = k+1)
    (u : ∃ B : ℝ, ∀ x, χ x ≤ B) (a : ∃ x, 0 < χ x)
    (p : ∀ x, 0 < χ x → HighSums (g.val x) (levi b χ x)) :
    PatchWeight g e (levelCut χ) := by
  obtain ⟨B,q⟩ := u
  obtain ⟨x,j⟩ := a
  refine ⟨level_smooth d,⟨QConvexity.Flatten.cut 0 B,fun y =>
    ⟨nonnegative _ _,monotone 0 (q y)⟩⟩,?_,⟨x,gamma_positive g d e s (p x j) j⟩⟩
  intro y
  rcases lt_or_ge 0 (χ y) with h|h
  · exact (gamma_positive g d e s (p y h) h).le
  exact (gamma_zero g (level_smooth d) (level_out b d h) e).ge

theorem Adjusted.weight [T2Space X] (h : Adjusted g φ ψ τ m) (d : A.RealCOn ∞ φ univ)
    (p : Perturbation g φ τ χ) (e : k ≤ n) (s : n = k+1) :
    PatchWeight m e (levelCut (φ+χ)) :=
  patch_weight m (real_add d p.smooth) e s p.bounded p.positive fun _ i =>
    h.perturb g d p i

theorem PatchWeight.open_positive (e : k ≤ n) (h : PatchWeight g e χ) :
    ∃ U : Opens X, (U : Set X).Nonempty ∧
      ∀ x ∈ U, 0 < gammaSum g (weightedMetric b h.smooth) e x := by
  refine ⟨⟨_,isOpen_lt continuous_const (continuous_gammaSum g (weightedMetric b h.smooth) e)⟩,
    ?_,fun _ i => i⟩
  exact h.positive

end ANNS.ChapterIII.Ohsawa.Hartogs
