module

public import ANNS.ChapterIII.DomainComparison
public import ANNS.ChapterIII.ExhaustionLevels
public import ANNS.ChapterIII.QuadraticEstimate
public import ANNS.ChapterIII.LeviChange
public import ANNS.ChapterIII.AffineLeviTrace

/-! # ANNS §2.10. The intrinsic complex tangent and the Levi trace along a holomorphic disc -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Metric Filter Real
variable {z w : ℂ} {g : ℂ → ℂ} {r ε : ℝ} {x p : H n}
variable {F L D : ℂ → H n}
open InnerProductSpace Hypersurface Defining Levi Jet
open scoped Laplacian ComplexOrder ComplexConjugate
variable {ρ σ : H n → ℝ} {u : H n}

/-- A defining function with negative side Ω. Only a germ is used. -/
structure Side (Ω : Opens (H n)) (ρ : H n → ℝ) (x : H n) : Prop where
  defines : Defines (frontier (Ω : Set (H n))) 2 ρ x
  sign : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ ρ y < 0

theorem Side.smooth (h : Side Ω ρ x) : ContDiffAt ℝ 2 ρ x :=
  h.defines.regularity.self_of_nhds

def Semipositive (ρ : H n → ℝ) (x : H n) : Prop :=
  ∀ u ∈ tangent ρ x, 0 ≤ form ρ x u u

def RegularBoundary (Ω : Opens (H n)) : Prop :=
  ∀ x ∈ frontier (Ω : Set (H n)), ∃ ρ, Side Ω ρ x

def LeviPseudoconvex (Ω : Opens (H n)) : Prop :=
  ∀ x ∈ frontier (Ω : Set (H n)), ∃ ρ, Side Ω ρ x ∧ Semipositive ρ x

theorem laplacian_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (z : ℂ) :
    Δ f z = sndD f z 1 1 + sndD f z Complex.I Complex.I := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  rfl

theorem imaginary_vector (a : AnalyticAt ℂ F z) :
    fderiv ℝ F z Complex.I = Complex.I • (fderiv ℝ F z 1) := by
  rw [a.differentiableAt.fderiv_restrictScalars ℝ]
  change fderiv ℂ F z Complex.I = Complex.I • (fderiv ℂ F z 1)
  rw [← map_smul,smul_eq_mul,mul_one]

theorem disc_levi (h : ContDiffAt ℝ 2 ρ (F z)) (a : AnalyticAt ℂ F z) :
    form ρ (F z) (fderiv ℝ F z 1) (fderiv ℝ F z 1) =
      ((Δ (ρ ∘ F) z / 4 : ℝ) : ℂ) := by
  have d := a.harmonicAt
  have e : sndD F z 1 1 + sndD F z Complex.I Complex.I = 0 :=
    (laplacian_pair F z).symm.trans d.2.self_of_nhds
  rw [form_real_diag h,laplacian_pair,sndD_comp h d.1,sndD_comp h d.1,
    imaginary_vector a,add_add_add_comm,← map_add,e,map_zero,zero_add]

theorem disc_tangent (h : ContDiffAt ℝ 2 ρ (F z)) (a : AnalyticAt ℂ F z)
    (m : IsLocalMax (ρ ∘ F) z) : fderiv ℝ F z 1 ∈ tangent ρ (F z) := by
  have k := h.differentiableAt (by norm_num)
  have j := m.hasFDerivAt_eq_zero
    (k.hasFDerivAt.comp z (a.differentiableAt.restrictScalars ℝ).hasFDerivAt)
  have e (v : ℂ) : fderiv ℝ ρ (F z) (fderiv ℝ F z v) = 0 :=
    DFunLike.congr_fun j v
  change del ρ (F z) _ = 0
  rw [partial_eq k,← imaginary_vector a,e,e]
  simp

theorem Semipositive.laplacian (p : Semipositive ρ (F z))
    (h : ContDiffAt ℝ 2 ρ (F z)) (a : AnalyticAt ℂ F z)
    (m : IsLocalMax (ρ ∘ F) z) : 0 ≤ Δ (ρ ∘ F) z := by
  have b := p _ (disc_tangent h a m)
  rw [disc_levi h a,Complex.zero_le_real,le_div_iff₀ (by norm_num),zero_mul] at b
  exact b

end ANNS.ChapterIII.Cartan.Boundary
