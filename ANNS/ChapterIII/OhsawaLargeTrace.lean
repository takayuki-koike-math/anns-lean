module

public import ANNS.ChapterIII.OhsawaRayleigh

/-! # ANNS III.2.192. A uniform trace lower bound from one large normal direction. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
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

theorem sum_gap {γ : Fin n → ℝ} {J : Finset (Fin n)} {l : ℝ}
    (p : 0 ≤ l) (h : ∀ i, -l ≤ γ i) {i : Fin n} (m : i ∈ J) (e : t ≤ γ i) :
    t - n*l ≤ ∑ j ∈ J, γ j := by
  have w := Finset.single_le_sum (f:=fun j => γ j + l)
    (fun j _ => by linarith [h j]) m
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at w
  have a : (J.card : ℝ) ≤ n := by exact_mod_cast
    (show J.card ≤ n by simpa using Finset.card_le_univ J)
  linarith only [w,e,p,mul_le_mul_of_nonneg_right a p]

theorem large_trace (a : G.PosDef) (l : M.IsHermitian)
    (h : ∀ v, -allowance n * Q G v ≤ Q M v) (e : (1/2) * Q G v < Q M v) :
    1/4 ≤ traceForm G M := by
  let d := increasingFrame a l
  obtain ⟨i,t,_⟩ := above_eigen d e
  rw [coframe_trace d]
  have b := sum_gap (allowance_pos n).le (lower_eigen d h) (Finset.mem_univ _) t.le
  linarith only [b,allowance_total n]

def Large (g : Fundamental.Metric b) (φ : X → ℝ) (τ : ℝ) (x : X) : Prop :=
  ∃ v, τ * Q (g.val x) v < Q (levi b φ x) v

def TwoLarge (g : Fundamental.Metric b) (φ : X → ℝ) (τ : ℝ) (x : X) : Prop :=
  ∀ F : H n →ₗ[ℂ] ℂ, ∃ v, F v = 0 ∧ τ * Q (g.val x) v < Q (levi b φ x) v

theorem Adjusted.high [T2Space X] (h : Adjusted g φ ψ τ m)
    (e : τ * Q (g.val x) v < Q (levi b φ x) v) :
    (1/2) * Q (m.val x) v < Q (levi b φ x) v := by
  rw [h.formula,Q_add,Q_scale]
  linarith

theorem Adjusted.trace [T2Space X] (h : Adjusted g φ ψ τ m)
    (d : A.RealCOn ∞ φ univ) (e : Large g φ τ x) : 1/4 ≤ traceLevi m φ x := by
  obtain ⟨v,l⟩ := e
  exact large_trace (m.property.1 x)
    (Plurisubharmonic.hermitian (center_smooth b d x)) (h.lower x) (h.high g l)

end ANNS.ChapterIII.Ohsawa.Hartogs
