module

public import ANNS.ChapterIII.OhsawaFiniteSigns

/-! # ANNS III.2.192. Construction and normalization of an oriented global equation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2440000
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

structure Equation (A : Atlas X) (Ω : Opens X) (ρ : X → ℝ) : Prop where
  smooth : A.RealCOn ∞ ρ univ
  thin : ∀ y ∈ Ω, Thin (ρ y)
  signed : ∀ y ∈ ∂₀ Ω, Signed A Ω ρ y

theorem SmoothBoundary.normalized [T2Space X] (h : SmoothBoundary A Ω)
    (k : IsCompact (closure (Ω : Set X))) : ∃ ρ, Equation A Ω ρ := by
  obtain ⟨ρ,p,l⟩ := h.defining k
  obtain ⟨B,t⟩ := k.exists_bound_of_continuousOn (real_cont p.smooth).continuousOn
  let c := Real.exp (-4) / (|B| + 1)
  have cp : 0 < c := by unfold c; positivity
  have d := real_smul p.smooth c
  refine ⟨_,d,fun y m => ?_,fun y m => ?_⟩
  · have q := mul_neg_of_pos_of_neg cp ((l y (subset_closure m)).1 m)
    change Thin (c * ρ y)
    refine ⟨q,(Real.log_lt_iff_lt_exp (neg_pos.mpr q)).mpr ?_⟩
    have o := t y (subset_closure m)
    rw [Real.norm_eq_abs] at o
    have u : -ρ y < |B| + 1 := by linarith [neg_le_abs (ρ y),le_abs_self B]
    rw [← mul_neg]
    exact (mul_lt_mul_of_pos_left u cp).trans_eq
      (div_mul_cancel₀ _ (by positivity : |B|+1 ≠ 0))
  exact ((l y (frontier_subset_closure m)).2 m).of_bounded d cp
    (Eventually.of_forall fun _ _ => le_rfl) (Eventually.of_forall fun _ _ => le_rfl)
    (fun z e => by simp [p.edge z e])

theorem Equation.zero (h : Equation A Ω ρ) (m : x ∈ ∂₀ Ω) : ρ x = 0 :=
  (h.signed x m).value

theorem Equation.regular (h : Equation A Ω ρ) (m : x ∈ ∂₀ Ω)
    (ha : A.Admits ⟨n,a⟩) (u : x ∈ a.source) :
    fderiv ℝ (ρ ∘ a.symm) (a x) ≠ 0 :=
  ((h.signed x m).chart ha u).regular

theorem oriented_global [T2Space X] (h : LeviBoundary b Ω) (s : PositivePoint b Ω)
    (k : IsCompact (closure (Ω : Set X))) :
    ∃ ρ, Equation A Ω ρ ∧ (∀ x ∈ ∂₀ Ω, LeviGood b ρ x) ∧
      ∃ x ∈ ∂₀ Ω, LeviSome b ρ x := by
  obtain ⟨ρ,d⟩ := h.smooth.normalized k
  exact ⟨ρ,d,fun x m => h.apply (d.signed x m),s.apply d.signed⟩

end ANNS.ChapterIII.Ohsawa.Hartogs
