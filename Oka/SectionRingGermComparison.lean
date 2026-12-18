module

public import Oka.SectionRingApproximation
public import Oka.AnalyticSpaceDescent

/-! A comparison on germs by finite jets. This applies to an arbitrary analytic source, even with nilpotents. -/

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

open IsLocalRing

theorem local_power {u : Y.LocalRing y →+* X.LocalRing x}
    (h : ∀ s, X.residue x (u s) = Y.residue y s)
    {s : Y.LocalRing y} {k : ℕ} (t : s ∈ maximalIdeal (Y.LocalRing y) ^ k) :
    u s ∈ maximalIdeal (X.LocalRing x) ^ k := by
  have l : Ideal.map u (maximalIdeal (Y.LocalRing y)) ≤ maximalIdeal (X.LocalRing x) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    exact (maximal_iff x _).mpr ((h r).trans ((maximal_iff y _).mp hr))
  exact ((Ideal.map_pow u _ k).le.trans (pow_le_pow_left' l k)) (Ideal.mem_map_of_mem u t)

theorem at_global (f : X ⟶ Y) (x : X) {y : Y} (e : f.base x = y) (s : Obj Y) :
    f.atPoint x e (global Y.R y s) = global X.R x (map f s) := by
  subst y
  exact pullAt_global f.lift x s

theorem compare (H : IsStein Y.A) (K : IsStein Z.A)
    (a : Obj Y →ₐ[ℂ] Obj X) (e : ∀ s : Obj Y, eval x (a s) = eval y s)
    (i : Y ⟶ Z) (g : X ⟶ Z) (t : map g = a.comp (map i)) (p : g.base x = i.base y)
    (r : Z.LocalRing (i.base y)) (s : Obj Y) (h : i.stalkMap y r = global Y.R y s) :
    g.atPoint x p r = global X.R x (a s) := by
  apply AnalyticEvaluation.separate (maximalIdeal.isMaximal (X.LocalRing x)).ne_top
  intro k
  obtain ⟨v,hv⟩ := approximate K (i.base y) k r
  have m := local_power (i.residue y) hv
  rw [map_sub,h,show i.stalkMap y (global Z.R (i.base y) v) = global Y.R y (map i v)
    from pullAt_global i.lift y v,← map_sub] at m
  have u := respects_power H a e m
  rw [map_sub,map_sub] at u
  have b := local_power (at_residue g x p) hv
  rw [map_sub,at_global,t,AlgHom.comp_apply] at b
  apply Ideal.Quotient.eq.mpr
  have l := (maximalIdeal (X.LocalRing x) ^ k).sub_mem b u
  rwa [sub_sub_sub_cancel_right] at l
end Oka.Grauert.AnalyticSpace.SectionRing
