module

public import Oka.SectionRingGermComparison

/-! A complex algebra map matching evaluations extends uniquely to homomorphisms of local rings at the matched points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SectionRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticSpace SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {d n : ℕ}

open IsLocalRing Coordinates

theorem base_comparison (K : IsStein Z.A)
    (a : Obj Y →ₐ[ℂ] Obj X) (e : ∀ s : Obj Y, eval x (a s) = eval y s)
    (i : Y ⟶ Z) (g : X ⟶ Z) (t : map g = a.comp (map i)) : g.base x = i.base y := by
  apply eval_injective K
  ext s
  rw [← eval_map,← eval_map,t,AlgHom.comp_apply,e]

structure Compatible (a : Obj Y →ₐ[ℂ] Obj X) (x : X) (y : Y)
    (φ : Y.LocalRing y →+* X.LocalRing x) : Prop where
  sections : ∀ s, φ (global Y.R y s) = global X.R x (a s)
  values : ∀ r, X.residue x (φ r) = Y.residue y r

theorem germ_unique (H : IsStein Y.A) {φ ψ : Y.LocalRing y →+* X.LocalRing x}
    (l : ∀ r, X.residue x (φ r) = Y.residue y r)
    (m : ∀ r, X.residue x (ψ r) = Y.residue y r)
    (e : ∀ s, φ (global Y.R y s) = ψ (global Y.R y s)) : φ = ψ := by
  apply RingHom.ext
  intro r
  apply AnalyticEvaluation.separate (maximalIdeal.isMaximal (X.LocalRing x)).ne_top
  intro k
  obtain ⟨s,h⟩ := approximate H y k r
  apply Ideal.Quotient.eq.mpr
  have t := (maximalIdeal (X.LocalRing x) ^ k).sub_mem (local_power l h) (local_power m h)
  rwa [map_sub,map_sub,e,sub_sub_sub_cancel_right] at t

theorem compatible_stalk (H : IsStein Y.A) (a : Obj Y →ₐ[ℂ] Obj X)
    (e : ∀ s : Obj Y, eval x (a s) = eval y s) :
    ∃! φ : Y.LocalRing y →+* X.LocalRing x, Compatible a x y φ := by
  obtain ⟨n,i,b⟩ := coordinates_at H y
  have k := (unramified_iff_onto i y).mp b
  obtain ⟨g,t⟩ := (affine_bijective X _).surjective (a.comp (map i))
  have p := base_comparison (euclidean_stein _) a e i g t
  have h : RingHom.ker (i.stalkMap y) ≤ RingHom.ker (g.atPoint x p) := by
    intro r hr
    have w := compare H (euclidean_stein _) a e i g t p r 0
      (by rw [map_zero]; exact hr)
    rw [map_zero,map_zero] at w
    exact w
  let φ := (i.stalkMap y).liftOfSurjective k ⟨g.atPoint x p,h⟩
  have l (r) : φ (i.stalkMap y r) = g.atPoint x p r :=
    DFunLike.congr_fun (RingHom.liftOfSurjective_comp _ k ⟨g.atPoint x p,h⟩) r
  have c : Compatible a x y φ := by
    constructor
    · intro s
      obtain ⟨r,hr⟩ := k (global Y.R y s)
      exact (congrArg φ hr.symm).trans ((l r).trans
        (compare H (euclidean_stein _) a e i g t p r s hr))
    intro r
    obtain ⟨s,rfl⟩ := k r
    rw [l,at_residue,i.residue]
  exact ⟨φ,c,fun _ d => germ_unique H d.values c.values fun s =>
    (d.sections s).trans (c.sections s).symm⟩
end Oka.Grauert.AnalyticSpace.SectionRing
