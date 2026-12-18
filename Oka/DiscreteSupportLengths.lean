module

public import Oka.AnalyticSpaceReduced
public import Oka.AnalyticJetLength
public import Oka.ExceptionalCompletion

/-! For a nonzero maximal-ideal power the next jet of a coherent stalk has strictly larger dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DiscreteSupport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing StalkModule LocalRank
variable {Y : AnalyticSpace} {N : SheafOfModules.{0} Y.R} {y : Y} {n k : ℕ}

theorem quotient_lt {V : Type} [AddCommGroup V] [Module ℂ V] {P Q : Submodule ℂ V}
    [FiniteDimensional ℂ (V ⧸ P)] [FiniteDimensional ℂ (V ⧸ Q)] (i : P < Q) :
    Module.finrank ℂ (V ⧸ Q) < Module.finrank ℂ (V ⧸ P) := by
  have s := Submodule.factor_surjective i.le
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_surjective s) fun e => ?_
  have a := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.symm).mpr s
  apply i.not_ge
  intro x u
  have v : P.mkQ x = 0 := a (by
    rw [map_zero,Submodule.factor_mk,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact u)
  exact (Submodule.Quotient.mk_eq_zero P).mp v

theorem power_le (N : SheafOfModules.{0} Y.R) (y : Y) (l : n ≤ k) :
    powers Y.T Y.scalars N y k ≤ powers Y.T Y.scalars N y n := by
  let _ := structureAt Y.scalars N y
  intro x h
  exact Exceptional.decreasing (maximal Y.T y) (G Y.scalars N y) l h

theorem power_lt (m : N.IsFiniteType)
    (t : powers Y.T Y.scalars N y n ≠ ⊥) :
    powers Y.T Y.scalars N y (n+1) < powers Y.T Y.scalars N y n := by
  let _ := Module.compHom (Y.LocalRing y) (StalkModule.constants Y.scalars y)
  let _ := structureAt Y.scalars N y
  let _ := tower Y.scalars N y
  apply (Submodule.restrictScalars_lt ℂ).mpr
  apply Exceptional.strict _ _ (StalkModule.krull Y.scalars N y Y.T Y.atlas m _
    (maximal_ne_top y Y.T Y.atlas))
  intro e
  apply t
  exact (congrArg (Submodule.restrictScalars ℂ) e).trans (Submodule.restrictScalars_bot _ _ _)

theorem length_lt (m : N.IsFiniteType)
    (t : powers Y.T Y.scalars N y n ≠ ⊥) :
    lengthAt Y.T Y.scalars N y n < lengthAt Y.T Y.scalars N y (n+1) := by
  let l := jet_finite Y.T Y.scalars N y Y.atlas (RingHom.ext Y.reduce_constant) m
  let _ := l n
  let _ := l (n+1)
  exact quotient_lt (power_lt m t)
end Oka.Grauert.DiscreteSupport
