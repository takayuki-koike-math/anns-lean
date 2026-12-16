module

public import ANNS.ChapterII.UnitBoundaryPhase

/-! # ANNS Exercise II.2, II.3.86. Evaluation on arbitrary loops with unbased phase and the sign in I.7.5. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.UnitBoundary

open ANNS.LineClass ANNS.AlgebraicTopology OrderedCech OrderedCech.Comparison
open OrderedCech.TopologicalComparison OrderedCech.Comparison.BaseMap
open AnnularExponential
attribute [local instance] has_ext
variable {X Y : TopCat.{0}}

open DegreeOne
theorem positive_value {G : Type} [AddCommGroup G] (z : Hs (GX ThreeArcs.X G) 1)
    (p : Path (1 : Circle) 1) :
    loopValue (X := ThreeArcs.X) p G (DegreeOne.comparison _ _ z) =
      winding (loopClass p) • ThreeArcs.sheafPeriod G z := by
  rw [ThreeArcs.sheafPeriod_apply,← eval_loop,← eval_loop]
  conv_lhs => rw [Cell.once_generates (loopClass p),map_zpow]
  exact map_zsmul _ _ _

theorem generator_value (p : Path (1 : Circle) 1) :
    loopValue (X := ThreeArcs.X) p ℤ (DegreeOne.comparison _ _ ThreeArcs.generatorClass) =
      winding (loopClass p) := by
  rw [positive_value,ThreeArcs.period_generator,zsmul_eq_mul,mul_one,Int.cast_id]

theorem divide (g : C(X,ℂˣ)) (a : ℂˣ) :
    δ (X := X) (g / ContinuousMap.const X a) = δ g := by
  obtain ⟨l,hl⟩ := exp_surjective a
  have h : δ (X := X) (ContinuousMap.const X a) = 0 :=
    (zero_iff _).mpr ⟨ContinuousMap.const X l,fun _ ↦ hl⟩
  have e := mul (X := X) (g / ContinuousMap.const X a) (ContinuousMap.const X a)
  rw [div_mul_cancel,h,add_zero] at e
  exact e.symm

theorem loop_cast {Z : TopCat.{0}} {x y : Z} (h : y = x)
    (p : Path x x) (a : SingularCohomology Z ℤ 1) :
    loopValue (p.cast h h) ℤ a = loopValue p ℤ a := by
  subst y
  rfl

def normalizedLoop (g : C(X,ℂˣ)) {x : X} (p : Path x x) : Path (1 : Circle) 1 :=
  basedPhase (g.comp p.toContinuousMap) (congrArg g (p.target.trans p.source.symm))

theorem exercise_II_2_general (g : C(X,ℂˣ)) {x : X} (p : Path x x) :
    loopValue p ℤ (DegreeOne.comparison X ℤ (δ g)) =
      -winding (loopClass (normalizedLoop g p)) := by
  let k := g / ContinuousMap.const X (g x)
  let h : (1 : Circle) = phaseMap k x := by
    change (1 : Circle) = phase (g x / g x)
    rw [phase_div,div_self']
  have he : (p.map (phaseMap k).hom.continuous).cast h h = normalizedLoop g p := by
    apply Path.ext
    funext t
    change phase (g (p t) / g x) = phase (g (p t)) / phase (g (p 0))
    rw [phase_div,p.source]
  rw [← divide g (g x),universal,map_neg,map_neg,comparison_pull,loop_pull,
    ← loop_cast (Z := ThreeArcs.X) h,he,generator_value]

theorem logarithm_iff [LocallyPathConnectedSpace X] (g : C(X,ℂˣ)) :
    (∃ L : C(X,ℂ), ∀ x, Exp (L x) = g x) ↔
      ∀ (x : X) (p : Path x x), winding (loopClass (normalizedLoop g p)) = 0 := by
  rw [← zero_iff]
  constructor
  · intro h x p
    have e := exercise_II_2_general g p
    rw [h,map_zero,map_zero,eq_neg_iff_add_eq_zero,zero_add] at e
    exact e
  · intro h
    apply comparison_injective ℤ
    apply loopValue_ext
    intro x p
    rw [exercise_II_2_general,h x p,neg_zero,map_zero,map_zero]

end ANNS.ChapterII.UnitBoundary
