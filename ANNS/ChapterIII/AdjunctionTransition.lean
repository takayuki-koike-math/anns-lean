module

public import ANNS.ChapterIII.AdjunctionJacobian

/-! # ANNS III.2.145 and Exercise III.3(i). The transition identity without a global splitting -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

open Atlas
variable (a : A.Pure 2) (b : B.Pure 1) (F : Y → X)
    (L : HolBundle.Object A 1) (s : ∀ x,L.V x)

variable {a b F L s} (c : RegularZero (B:=B) a F L s) {p y : Y}

variable {q : Y}

theorem transport_tangent (hp : y ∈ region b c p) (hq : y ∈ region b c q) :
    a.velocity (F p) (F q) (F y) (tangent a b F p y) =
      jac b p q y • tangent a b F q y := by
  rw [tangent,tangent,mapD_change a b F c.immersion.regular hp.1.1 hp.1.2.1 hq.1.1 hq.1.2.1,
    velocity_one b hp.1.1 hq.1.1,map_smul]

theorem correction_change (hp : y ∈ region b c p) (hq : y ∈ region b c q) :
    correction b c q y * jac b p q y =
      correction b c p y * (jac a (F p) (F q) (F y) *
        factor L (chooseFrame F L p) (chooseFrame F L q) (F y)) := by
  let w := axis c p
  let z := a.velocity (F p) (F q) (F y) w
  have hg : conormal a F L s p y w = factor L (chooseFrame F L p) (chooseFrame F L q) (F y) *
      conormal a F L s q y z :=
    normal_change a s (c.good _) (c.zero _) hp.1.2.2 hq.1.2.2 hp.1.2.1 hq.1.2.1 w
  have hn : conormal a F L s q y z ≠ 0 := fun e => hp.2 (hg.trans (by rw [e,mul_zero]))
  have he := velocity_area a hp.1.2.1 hq.1.2.1 (tangent a b F p y) w
  rw [transport_tangent c hp hq,area_smul,correction_formula c hq,correction_formula c hp,hg] at he
  apply mul_right_cancel₀ hn
  dsimp [z]
  linear_combination he

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction