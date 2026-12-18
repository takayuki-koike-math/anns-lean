module

public import Oka.GenericCohomologyTheorem
public import Oka.AnalyticSpacePasteUniversal

/-! Stability of simultaneous flatness, local freeness and base change under arbitrary maps into the good locus. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Generic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 225000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing StalkModule RegularSequence RelativeFlatness
open scoped ENat
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y} {M : SheafOfModules.{0} X.R}
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y} {y : Y} {q n r : ℕ}
variable {E F : Set Y} {U : Opens Y}

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem outside_iff :
    y ∉ exceptional f M ↔ FlatAlong f.lift M y X.scalars ∧
      ∀ q, Epi (pointMap f M q y) := by
  rw [outside]
  refine and_congr_right fun l => ?_
  refine (FlatFamily.all_degrees f.lift Y.scalars X.scalars X.atlas Y.atlas h m
    Y.coherent y l).trans (forall_congr' fun q => ?_)
  exact (TraceBase.good f.lift q Y.scalars y X.scalars X.atlas Y.atlas h).trans
    (epic_iff f M q y h).symm

theorem universal (sq : IsPullback j g f i)
    (t : ∀ z, i.base z ∉ exceptional f M) (q : ℕ) :
    BaseChange.CommutesUniversally g ((BaseChange.pull j).obj M) q := by
  intro T u
  let d := FibreProduct.canonical g u
  have := base_change h m sq t q
  have w := (BaseChange.horizontal_iso sq d q M).mp
    (base_change h m (d.paste_horiz sq) (fun z => t (u.base z)) q)
  exact (isIso_comp_left_iff ((BaseChange.pull u).map (BaseChange.change sq q M))
    (BaseChange.change d q _)).mp w

theorem stable (sq : IsPullback j g f i)
    (t : ∀ z, i.base z ∉ exceptional f M) (z : Z) :
    z ∉ exceptional g ((BaseChange.pull j).obj M) := by
  apply (outside_iff (BaseChange.proper_module sq h) (BaseChange.coherent_pull _ m)).mpr
  refine ⟨BaseChange.flat_module sq m z ((outside _ _ _).mp (t z)).1,fun q => ?_⟩
  have : IsIso (pointMap g ((BaseChange.pull j).obj M) q z) :=
    universal h m sq t q pt (pointIn z)
  infer_instance
end Oka.Grauert.AnalyticSpace.Cohomology.Generic
