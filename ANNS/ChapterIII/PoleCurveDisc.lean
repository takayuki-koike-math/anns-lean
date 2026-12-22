module

public import ANNS.ChapterIII.PoleObstruction
public import ANNS.ChapterIII.CurveChangeDisk

/-! # ANNS V.4.6. The holomorphic derivative of the conjugate part on a curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open NormalJet NormalJet.Patches
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable (B : IsSubmanifold A S) (P : Patches A S J 1)
variable {ρ t a : J → J → X → ℂ}
open AnalyticGeometry.Intersection.CurveChange Metric
variable {v : J → S → ℂ} {p q : S → ℂ}

def tangentChart (i : J) : OpenPartialHomeomorph S ℂ :=
  (P.frame i).chart.trans coordOne.toHomeomorph.toOpenPartialHomeomorph

def barPart (i : J) (q : S → ℂ) (ζ : ℂ) : ℂ :=
  conj (q ((tangentChart P i).symm ζ))

variable {P B}

theorem tangent_mem (hi : z ∈ P.U i) : z ∈ (tangentChart P i).source :=
  ⟨P.inside i hi,trivial⟩

theorem barPart_analytic (hi : z ∈ P.U i) (hq : B.atlas.AntiholomorphicAt q z) :
    AnalyticAt ℂ (barPart P i q) (tangentChart P i z) := by
  have h : B.atlas.Good (fun u => conj (q u)) z := hq
  have hg := (good_iff (B.admits (P.frame i)) (P.inside i hi)).mp h
  let f := fun y : S => conj (q y)
  change AnalyticAt ℂ (f ∘ (P.frame i).chart.symm) ((P.frame i).chart z) at hg
  change AnalyticAt ℂ ((f ∘ (P.frame i).chart.symm) ∘ coordOne.symm)
    (coordOne ((P.frame i).chart z))
  exact hg.comp_of_eq (coordOne.symm.analyticAt _) (coordOne.symm_apply_apply _)

theorem derivative_zero (hi : z ∈ P.U i) (hp : B.atlas.Good p z)
    (hq : B.atlas.AntiholomorphicAt q z)
    (he : Set.EqOn (v i) (p+q) (P.U i)) (hv : B.atlas.Good (v i) z) :
    deriv (barPart P i q) (tangentChart P i z) = 0 := by
  let d := tangentChart P i
  have hg : B.atlas.Good q z := by
    apply (good_sub hv hp).congr
    filter_upwards [(P.U i).isOpen.eventually_mem hi] with y hy
    rw [he hy,Pi.add_apply,add_sub_cancel_left]
  have eq : barPart P i q =ᶠ[𝓝 (d z)] fun _ => conj (q z) :=
    ((d.tendsto_symm (tangent_mem hi)).eventually (hg.constant_near hq)).mono
      fun _ e => congrArg (conj : ℂ → ℂ) e
  exact (eq.deriv_eq).trans (deriv_const _ _)

theorem locally_constant {f : ℂ → ℂ} {c : ℂ} (h : AnalyticAt ℂ f c)
    (he : ∀ᶠ x in 𝓝 c, deriv f x = 0) :
    ∀ᶠ x in 𝓝 c, f x = f c := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (he.and h.eventually_analyticAt)
  filter_upwards [ball_mem_nhds c hr] with x hx
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
    (fun _ h => (hs h).2.differentiableAt.differentiableWithinAt)
    (fun _ h => (hs h).1) hx (mem_ball_self hr)

theorem punctured_derivative (hi : z ∈ P.U i) (hp : B.atlas.Good p z)
    (hq : B.atlas.AntiholomorphicAt q z)
    (he : Set.EqOn (v i) (p+q) (P.U i)) (hv : ¬ B.atlas.Good (v i) z) :
    ∀ᶠ y in 𝓝[≠] z, deriv (barPart P i q) (tangentChart P i y) ≠ 0 := by
  let d := tangentChart P i
  have hd := tangent_mem hi
  have h := barPart_analytic hi hq
  rcases h.deriv.eventually_eq_zero_or_eventually_ne_zero with e | e
  · exfalso
    apply hv
    apply (good_add hp (show B.atlas.Good (fun _ => q z) z from analyticAt_const)).congr
    filter_upwards [(P.U i).isOpen.eventually_mem hi,
      (d.continuousAt hd).eventually (locally_constant h e)] with y hy h'
    change conj (q (d.symm (d y))) = conj (q (d.symm (d z))) at h'
    rw [d.left_inv (tangent_mem hy),d.left_inv hd] at h'
    rw [he hy,Pi.add_apply,(starRingEnd ℂ).injective h']
  exact (disk_punctured hd).eventually e

end ANNS.ChapterIII.UedaLevi
