module

public import Oka.GrauertDegreeZero
public import Oka.ParameterComparison

/-! Regularity survives the zeroth derived direct image for any lifted map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}


theorem push_mono (i : M ⟶ N) (hi : Mono i) : Mono ((direct u.σ).map i) := by
  constructor
  intro P v w e
  ext U x
  apply (upstairs u.σ M U.unop).injective
  apply Cech.inj hi (pre f U.unop)
  exact congrArg (fun a => upstairs u.σ N U.unop (action a U.unop x)) e

theorem zeroth_regular (M : SheafOfModules.{0} R) (z : Coeff S ⊤)
    (h : Regular u M z) : Mono (times D (image u M 0) z) := by
  have hm : Mono (times D (push u.σ M) z) := by
    rw [← push_times]
    exact push_mono u _ h
  have : Mono (times D (image u M 0) z ≫ (zeroth u.σ M).hom) := by
    rw [natural]
    exact mono_comp _ _
  exact mono_of_mono (times D (image u M 0) z) (zeroth u.σ M).hom

end Oka.Grauert.Parameter
