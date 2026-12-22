module

public import ANNSUedaBridge.WideAnalytic
public import ANNSUedaBridge.WideLinearization

/-! # ANNS III.3.11. Two equivalent formulations of the local obstruction. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}

/-- Analytic conjugacy by a degree-one real lift, with analytic inverse. -/
def RotationConjugate (V : CircleDeg1Liftˣ) (θ : ℝ) :=
  ∃ L : CircleDeg1Liftˣ, AnalyticOnNhd ℝ (L:CircleDeg1Lift) univ ∧
    AnalyticOnNhd ℝ (↑L⁻¹:CircleDeg1Lift) univ ∧
    ∀ x : ℝ, (V:CircleDeg1Lift) ((L:CircleDeg1Lift) x) = (L:CircleDeg1Lift) (x+θ)

def LocalObstruction (θ : ℝ) :=
  ArbitrarilyClose θ (fun V => ¬ RotationConjugate V θ)

def WideObstruction (θ : ℝ) :=
  ArbitrarilyWide θ (fun V => ¬ RotationConjugate V θ)

theorem wide_iff_local_obstruction (θ : ℝ) :
    WideObstruction θ ↔ LocalObstruction θ :=
  wide_iff_close θ _

theorem LocalObstruction.not_brjuno (a : LocalObstruction θ) (h : Irrational θ) :
    ¬ IsBrjuno θ := by
  intro b
  obtain ⟨ε,e,m⟩ := lifted h b zero_lt_one
  obtain ⟨V,F,n,u,v,p,w⟩ := a 1 zero_lt_one ε e
  obtain ⟨_,L,_,_,_,_,t⟩ := m V F n u v p
  exact w ⟨L,t⟩

theorem WideObstruction.not_brjuno (a : WideObstruction θ) (h : Irrational θ) :
    ¬ IsBrjuno θ :=
  ((wide_iff_local_obstruction θ).mp a).not_brjuno h

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
