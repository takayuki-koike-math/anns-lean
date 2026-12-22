module

public import ANNS.ChapterIII.LocalBlowInverse
public import ANNS.ChapterIII.LocalBlowExceptional

/-! # ANNS III.2.71–72. Transversality on the complement of the discrete exceptional set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1320000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
open ANNS.ChapterIII.Coherence
open StrictBlowup RegularCenter

attribute [local instance] Parallel.Family.open_enter
variable {F : Parallel.Family ι R}
open Monomial Monomial.LocalCrossing Monomial.Depth
open ANNS.ChapterIII.ComplexTangent
open Atlas ChartModel LocalCoordinates
variable {c : T ⟶ S} {y : T.space}
variable {D : ι → Set R.space} {a : Finset ι}
variable {s : Finset (Fin n)} {f : H n → H n}
open NaturalTower NaturalTower.Sheets
variable {φ : ℂ → ℂ} {z : H 3} {p : (surface φ).space}

/-- Keep x and use the two equations of the sheets as coordinates. -/
def transverseMap (φ : ℂ → ℂ) (z : H 3) : H 3 :=
  triple (z 0) (z 2) (z 2 - eqn φ (foot z))

theorem transverse_analytic (u : ∀ t, AnalyticAt ℂ φ t) (z : H 3) :
    AnalyticAt ℂ (transverseMap φ) z :=
  triple_analytic (Sheets.projection 0 z) (Sheets.projection 2 z)
    ((Sheets.projection 2 z).sub ((eqn_analytic u _).comp (foot_analytic z)))

/-- A tangent vector in the kernel kills x, z and y². This argument
does not require a choice of a branch of the square root. -/
theorem transverse_bijective (u : ∀ t, AnalyticAt ℂ φ t) (a : z 1 ≠ 0) :
    Function.Bijective (fderiv ℂ (transverseMap φ) z) := by
  let L := (fderiv ℂ (transverseMap φ) z).toLinearMap
  suffices h : Function.Injective L from ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  change (fderiv ℂ (transverseMap φ) z) v = 0 at hv
  have k (g : H 3 → ℂ) (w : AnalyticAt ℂ g (transverseMap φ z)) :
      (fderiv ℂ (g ∘ transverseMap φ) z) v = 0 := by
    rw [fderiv_comp _ w.differentiableAt (transverse_analytic u z).differentiableAt,
      ContinuousLinearMap.comp_apply,hv,map_zero]
  have p (i : Fin 3) : fderiv ℂ (fun x : H 3 => x i) z =
      (ContinuousLinearMap.proj i : H 3 →L[ℂ] ℂ) := (hasFDerivAt_apply i z).fderiv
  have vx := k _ (Sheets.projection 0 _)
  have vz := k _ (Sheets.projection 1 _)
  change (fderiv ℂ (fun x : H 3 => x 0) z) v = 0 at vx
  change (fderiv ℂ (fun x : H 3 => x 2) z) v = 0 at vz
  rw [p] at vx vz
  let g (w : H 3) := w 1 - w 2 + w 0 * φ (w 0)^2
  have ga (w : H 3) : AnalyticAt ℂ g w :=
    ((Sheets.projection 1 w).sub (Sheets.projection 2 w)).add
      ((Sheets.projection 0 w).mul (((u _).comp (Sheets.projection 0 w)).pow 2))
  have e : g ∘ transverseMap φ = fun x : H 3 => (x 1)^2 := by
    funext x
    change x 2 - (x 2 - ((x 1)^2 - x 0 * φ (x 0)^2)) + x 0 * φ (x 0)^2 = (x 1)^2
    ring
  have vy := k g (ga _)
  rw [e,fderiv_fun_pow 2 (Sheets.projection 1 z).differentiableAt,p,
    smul_apply,smul_eq_mul] at vy
  have d : (2 : ℕ) • (z 1)^(2-1 : ℕ) ≠ 0 := by
    rw [nsmul_eq_mul]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ a)
  funext i
  fin_cases i
  · exact vx
  · exact (mul_eq_zero.mp vy).resolve_left d
  exact vz

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
