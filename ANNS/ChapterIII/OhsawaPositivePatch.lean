module

public import ANNS.ChapterIII.OhsawaSmallCut

/-! # ANNS III.2.192. Construction of a nonempty bounded positive patch in the open manifold. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2120000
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

structure Perturbation (g : Fundamental.Metric b) (φ : X → ℝ) (τ : ℝ) (χ : X → ℝ) : Prop where
  smooth : A.RealCOn ∞ χ univ
  bounded : ∃ B : ℝ, ∀ x, φ x + χ x ≤ B
  positive : ∃ x, 0 < φ x + χ x
  lower : ∀ x v, -allowance n * Q (g.val x) v ≤ Q (levi b χ x) v
  large : ∀ x, 0 < φ x + χ x → TwoLarge g φ τ x

theorem Equation.perturb [T2Space X] (d : Equation A Ω ρ) (k : IsCompact (closure (Ω : Set X)))
    (l : PositivePoint b Ω) (τ : ℝ) :
    ∃ χ, Perturbation (openMetric g Ω) (profile ∘ inside Ω ρ) τ χ := by
  obtain ⟨x,e,q⟩ := l.apply d.signed
  obtain ⟨U,u,o,i⟩ := mem_nhds_iff.mp (d.plane g e q τ)
  obtain ⟨r,s,a,w,j⟩ := small_cut g (U:=⟨U,o⟩) (x:=x) i k
  obtain ⟨B,v⟩ := k.exists_bound_of_continuousOn (real_cont s).continuousOn
  refine ⟨inside Ω r,inside_smooth b (fun x _ => s x trivial),⟨B,?_⟩,
    d.positive_inside e (real_cont s) a,?_,?_⟩
  · intro y
    have b := v y.val (subset_closure y.property)
    rw [Real.norm_eq_abs] at b
    change profile (ρ y.val) + r y.val ≤ B
    linarith only [b,le_abs_self (r y.val),profile_neg (d.thin _ y.property)]
  · intro y v
    rw [levi_inside]
    exact j y.val (subset_closure y.property) v
  intro y t
  have m : y.val ∈ U := by
    by_contra r'
    change 0 < profile (ρ y.val) + r y.val at t
    rw [w y.val r',add_zero] at t
    exact (profile_neg (d.thin _ y.property)).not_gt t
  rw [show profile ∘ inside Ω ρ = inside Ω (profile ∘ ρ) from rfl]
  exact TwoLarge.inside g (u m y.property) y.property

def HighSums (G M : OneOne.Mat n) : Prop :=
  (∀ v, -(2*allowance n) * Q G v ≤ Q M v) ∧
  ∀ F : H n →ₗ[ℂ] ℂ, ∃ v, F v = 0 ∧ (1/2-allowance n)*Q G v < Q M v

theorem Adjusted.perturb [T2Space X] (h : Adjusted g φ ψ τ m)
    (d : A.RealCOn ∞ φ univ) {χ : X → ℝ} (p : Perturbation g φ τ χ)
    (u : 0 < (φ+χ) x) : HighSums (m.val x) (levi b (φ+χ) x) := by
  have a (v : H n) : -allowance n * Q (m.val x) v ≤ Q (levi b χ x) v := by
    have b := (le_add_of_nonneg_right (by positivity)).trans (h.radial x v)
    exact (mul_le_mul_of_nonpos_left b (neg_nonpos.mpr (allowance_pos n).le)).trans (p.lower x v)
  have e : levi b (φ+χ) x = levi b φ x + levi b χ x :=
    Strict.matrix_add (center_smooth b d x) (center_smooth b p.smooth x)
  rw [e]
  constructor
  · intro v
    rw [Q_add]
    linarith only [a v,h.lower x v]
  intro F
  obtain ⟨v,t,r⟩ := p.large x u F
  refine ⟨v,t,?_⟩
  rw [Q_add]
  linarith only [a v,h.high g r]

end ANNS.ChapterIII.Ohsawa.Hartogs
