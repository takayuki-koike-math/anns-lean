module

public import Oka.SectionRingFaithful

/-! Evaluation characters on a Stein space are exactly the complex characters with finitely generated kernels. -/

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

theorem character_iff (H : IsStein X.A) (a : Obj X →ₐ[ℂ] ℂ) :
    (∃! x : X, eval x = a) ↔ (RingHom.ker a.toRingHom).FG := by
  constructor
  · rintro ⟨x,rfl,_⟩
    exact vanishing_fg H x
  intro h
  let J : Ideal (Obj X) := RingHom.ker a.toRingHom
  have j : (1 : Obj X) ∉ J := by
    change ¬ (a 1 = 0)
    rw [map_one]
    exact one_ne_zero
  have z : ∃ x : X, J ≤ vanishing x := by
    by_contra! t
    apply j
    apply (GlobalZeros.global_fg X.T H X.coherent J h 1).mpr
    intro x
    obtain ⟨s,l,m⟩ := Set.not_subset.mp (show ¬ (J : Set (Obj X)) ⊆ vanishing x from t x)
    have u : IsUnit (global X.R x s) :=
      (StalkRing.unit_iff X.T X.atlas _).mpr m
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ l) u]
    exact Submodule.mem_top
  obtain ⟨x,k⟩ := z
  have e : eval x = a := by
    ext s
    have t : s - X.scalars (a s) ∈ J := by
      change a (s - X.scalars (a s)) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (a.commutes _).symm
    have v := (vanishing_iff _ _).mp (k t)
    rw [map_sub,eval_scalar] at v
    exact sub_eq_zero.mp v
  exact ⟨x,e,fun y ey => eval_injective H (ey.trans e.symm)⟩

def RespectsPoints (a : Obj Y →ₐ[ℂ] Obj X) : Prop :=
  ∀ x : X, (RingHom.ker ((eval x).comp a).toRingHom).FG

theorem respects_iff (H : IsStein Y.A) (a : Obj Y →ₐ[ℂ] Obj X) :
    RespectsPoints a ↔ ∀ x : X, ∃! y : Y, ∀ s : Obj Y, eval x (a s) = eval y s := by
  unfold RespectsPoints
  apply forall_congr'
  intro x
  rw [← character_iff H]
  exact existsUnique_congr fun y => ⟨fun h s => (DFunLike.congr_fun h s).symm,
    fun h => AlgHom.ext fun s => (h s).symm⟩

theorem respects_map (H : IsStein Y.A) (f : X ⟶ Y) : RespectsPoints (map f) := by
  intro x
  have e : (eval x).comp (map f) = eval (f.base x) := AlgHom.ext fun s => eval_map f s x
  rw [e]
  exact vanishing_fg H _
end Oka.Grauert.AnalyticSpace.SectionRing
