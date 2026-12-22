module

public import ANNS.ChapterIII.BumpRegular

/-! # ANNS III.2.158. Preserving strict positivity and regularity throughout the construction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}
variable {V Q : Opens X} {w : X → ℝ} {ι : Type} {P : ι → Site A}
variable {D₀ : (X → ℝ) → Prop}
variable {a : Coordinate A} {s : Site A} {K : Set X}

open Complex (I)

theorem correction_conj (B : Hess n) (z : H n) :
    correction B (I • z) (I • z) = -correction B z z := by
  change (4:ℝ)⁻¹ * (B (I • z) (I • z) - B (I • I • z) (I • I • z)) =
    -((4:ℝ)⁻¹ * (B z z - B (I • z) (I • z)))
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,map_neg,neg_apply]
  ring

theorem corrected_pair (a : ContDiffAt ℝ 2 f x) (B : Hess n) (z : H n) :
    hessian (f - bilSq (correction B)) x z z +
      hessian (f - bilSq (correction B)) x (I • z) (I • z) =
        4 * Chain.quad f x z := by
  change sndD (fun y => f y - bilSq (correction B) y) x z z +
    sndD (fun y => f y - bilSq (correction B) y) x (I • z) (I • z) = _
  rw [sndD_sub a (bilSq_smooth _).contDiffAt,sndD_sub a (bilSq_smooth _).contDiffAt,
    Chain.quad_real]
  unfold sndD
  rw [bilSq_hess,bilSq_hess,correction_conj]
  ring

theorem PositiveOn.strict {B : Hess n} (h : PositiveOn B f D) (i : x ∈ D) :
    StrictAt (Plane.ofReal f) x := by
  obtain ⟨d,u⟩ := h x i
  apply (Chain.strict_at d).mpr
  intro z hz
  have q := add_pos (u _ hz) (u _ (smul_ne_zero Complex.I_ne_zero hz))
  rw [corrected_pair d] at q
  linarith

theorem Site.strict (h : s.Good v) (g : Smooth A v) (i : p ∈ s.dom) :
    CkStrictAt A 2 v p :=
  g.joint (a := s.b.a) i.1 (PositiveOn.strict h (ball_subset_closedBall i.2))

theorem Region.le_of_pos (b : Region A) {x : X} (h : 0 < b.cutoff x) : x ∈ b.dom :=
  b.localized x h.ne'

def StrictControl (P : ι → Site A) (v : X → ℝ) : Prop :=
  Smooth A v ∧ ∀ i, ∀ x ∈ (P i).outer, Regular A v x

theorem controlled_stable [T2Space X] [Finite ι] (d : Coordinates A) (P : ι → Site A) :
    StableUnder P (StrictControl P) := by
  intro u e j
  have l : Smooth A (P j).bump := Smooth.of_extends ((P j).b.smooth d)
  have k : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, ∀ x ∈ (P i).outer, Regular A (lower (P j) t u) x :=
    eventually_all.mpr fun i => e.1.regular_compact l (P i).b.compact (e.2 i)
  exact k.mono fun t ht => ⟨e.1.perturbed l t,ht⟩

theorem StrictDefiner.prepare [T2Space X] (e : StrictDefiner A v U)
    (d : Coordinates A) (k : IsCompact (closure (U : Set X))) (i : frontier (U : Set X) ⊆ W) :
    ∃ (J : Type) (_ : Finite J) (P : J → Site A), Prepared P v U W ∧ StrictControl P v := by
  let L : Opens X := ⟨{x | Regular A v x},e.smooth.regular_open⟩
  obtain ⟨J,t,S,h,c⟩ := Prepared.select (U := U) (v := v) (W := W) d k
    (fun s => ∀ x ∈ s.outer, Regular A v x) (by
      intro x hx
      obtain ⟨s,a,l,g,u⟩ := Site.prepare d e.defines x hx (W := W ⊓ L)
        ⟨i hx,e.regular _ hx⟩
      exact ⟨s,a,l,fun _ hy => (g hy).1,u,fun _ hy => (g hy).2⟩)
  exact ⟨J,t,S,h,e.smooth,c⟩

end ANNS.ChapterIII.Bumping.Support


