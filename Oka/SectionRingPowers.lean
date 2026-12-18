module

public import Oka.SectionRingFaithful

/-! Powers of the global point ideal agree with order of vanishing in the local ring on every Stein space. -/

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

theorem vanishing_away (H : IsStein X.A) {p q : X} (h : q ≠ p) :
    Ideal.map (global X.R q) (vanishing p) = ⊤ := by
  obtain ⟨s,u⟩ := ((Forster.stein_iff X).mp H).2 q p h
  let t := s - X.scalars (eval p s)
  have k : t ∈ vanishing p := by
    rw [vanishing_iff]
    unfold t
    rw [map_sub,eval_scalar,sub_self]
  have l : IsUnit (global X.R q t) := by
    apply (StalkRing.unit_iff X.T X.atlas _).mpr
    change eval q t ≠ 0
    unfold t
    rw [map_sub,eval_scalar,eval_eq,eval_eq]
    exact sub_ne_zero.mpr u
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ k) l

theorem power_iff (H : IsStein X.A) (x : X) (s : Obj X) (n : ℕ) :
    s ∈ vanishing x ^ n ↔ global X.R x s ∈ maximalIdeal (X.LocalRing x) ^ n := by
  rw [GlobalZeros.global_fg X.T H X.coherent _ (Ideal.FG.pow (vanishing_fg H x)) s]
  constructor
  · intro k
    rw [← vanishing_stalk H x,← Ideal.map_pow]
    exact k x
  intro k y
  rw [Ideal.map_pow]
  by_cases e : y = x
  · subst y
    rwa [vanishing_stalk H]
  · rw [vanishing_away H e,Ideal.top_pow]
    exact Submodule.mem_top

theorem respects_power (H : IsStein Y.A) (a : Obj Y →ₐ[ℂ] Obj X)
    (e : ∀ s : Obj Y, eval x (a s) = eval y s)
    {s : Obj Y} {k : ℕ} (h : global Y.R y s ∈ maximalIdeal (Y.LocalRing y) ^ k) :
    global X.R x (a s) ∈ maximalIdeal (X.LocalRing x) ^ k := by
  let u := (global X.R x).comp a.toRingHom
  have b : Ideal.map u (vanishing y) ≤ maximalIdeal (X.LocalRing x) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro t ht
    exact (maximal_iff x _).mpr ((e t).trans ht)
  apply (Ideal.map_pow u (vanishing y) k).le.trans (pow_le_pow_left' b k)
  exact Ideal.mem_map_of_mem u ((power_iff H y s k).mpr h)
end Oka.Grauert.AnalyticSpace.SectionRing
