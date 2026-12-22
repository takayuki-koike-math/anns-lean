module

public import ANNS.ChapterIII.OhsawaBoostMetric
public import ANNS.ChapterIII.ExhaustionLength
public import ANNS.ChapterIII.MetricDensityRatio

/-! # ANNS III.2.192. Completeness of the Kähler metric in (227) via radial control. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2560000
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

open Manifold Bundle Bornology
local notation "T₀" => 𝓘(ℝ,H n)

theorem controls_height (s : A.RealCOn ∞ ψ univ)
    (h : BarrierAt g φ ψ c x) (p : c < τ) (v : H n) :
    (fderiv ℝ (ψ ∘ (b.coord x).symm) (b.coord x x) v)^2 ≤ OneOne.g (boost g φ τ x) v v := by
  have e := del_bound ((center_smooth b s x).differentiableAt (by simp)) v
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at e
  have w := boost_lower g τ h v
  have a := mul_nonneg (sub_nonneg.mpr p.le) (Q_nonneg (g.property.1 x).posSemidef v)
  rw [g_eq]
  change _ ≤ 2 * Q (boost g φ τ x) v
  linarith only [e,w,a,sq_nonneg (‖del (ψ ∘ (b.coord x).symm) (b.coord x x) v‖)]

theorem enlarged_bound (d : A.RealCOn ∞ φ univ) (s : A.RealCOn ∞ ψ univ)
    (h : ∀ x, BarrierAt g φ ψ c x) (p : c < τ) :
    letI := b.charted
    ∀ (x : X) (v : TangentSpace T₀ x),
      ‖mfderiv T₀ 𝓘(ℝ,ℝ) ψ x v‖ ≤ (enlarged g d h p).tNorm x v := by
  let := b.charted
  intro x v
  have hx := (b.realCAt_iff.mp (s x trivial)).mdifferentiableAt (by simp)
  have he : mfderiv T₀ 𝓘(ℝ,ℝ) ψ x v =
      fderiv ℝ (ψ ∘ (b.coord x).symm) (b.coord x x) (tangentSpaceCastModel T₀ x v) := by
    unfold mfderiv
    rw [ite_eq_left hx,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
    rfl
  apply le_of_sq_le_sq _ (by let := (enlarged g d h p).bundle; exact norm_nonneg v)
  rw [norm_tangentSpace_vectorSpace,he,Fundamental.Metric.tNorm_sq]
  change ‖fderiv ℝ (ψ ∘ (b.coord x).symm) (b.coord x x) (tangentSpaceCastModel T₀ x v)‖^2 ≤ _
  rw [Real.norm_eq_abs,sq_abs]
  exact controls_height g s (h x) p _

theorem enlarged_complete [T2Space X] (d : A.RealCOn ∞ φ univ) (s : A.RealCOn ∞ ψ univ)
    (k : ∀ r : ℝ, IsCompact (closure {x | ψ x < r}))
    (h : ∀ x, BarrierAt g φ ψ c x) (p : c < τ) : (enlarged g d h p).Complete := by
  let := (enlarged g d h p).lengthSpace
  exact Fundamental.Metric.complete_of_sublevels ψ k ((enlarged g d h p).controls_distance s
    (enlarged_bound g d s h p))

theorem enlarged_dominates (d : A.RealCOn ∞ φ univ)
    (h : ∀ x, BarrierAt g φ ψ c x) (p : c < τ) (t : c+1 < τ) :
    HodgeVolume.Dominates (enlarged g d h p) g := fun x => boost_dominates g d (h x) t

end ANNS.ChapterIII.Ohsawa.Hartogs
