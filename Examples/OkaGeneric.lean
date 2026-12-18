import Oka.GenericCohomologyTheorem
import Oka.GenericCohomologyPieces
import Oka.GenericCohomologyLayers
import Oka.RelativeFlatnessTheorem
import Oka.SmoothLocusSingular

#check Oka.Grauert.AnalyticSpace.Cohomology.Generic.generic
#check Oka.Grauert.AnalyticSpace.Cohomology.Generic.strata
#check Oka.Grauert.AnalyticSpace.Cohomology.Generic.on_base
#check Oka.Grauert.AnalyticSpace.RelativeFlatness.analytic
#check Oka.Grauert.AnalyticSpace.SmoothLocus.analytic

open Set CategoryTheory CategoryTheory.Limits Oka Oka.Stein
open Oka.AnalyticSheaf Oka.Transfer Oka.Grauert Oka.Grauert.AnalyticSpace
open Oka.Grauert.AnalyticSpace.Cohomology.Generic

variable {X Y : AnalyticSpace} {f : X ⟶ Y} {M : SheafOfModules.{0} X.R}

-- A single exceptional set works for every degree and every new base.
example (h : ProperSupport f.base M) (m : Coherent X.R M)
    (red : ∀ y : Y, IsReduced (Y.LocalRing y)) :
    ∃ E : Set Y, AnalyticSubset Y.A E ∧ Dense Eᶜ ∧
      ∀ (Z : AnalyticSpace) (i : Z ⟶ Y), (∀ z, i.base z ∉ E) →
        ∀ q, IsIso (BaseChange.comparison f i q M) := by
  obtain ⟨E, hE, hd, _, hbc⟩ := Cohomology.Generic.generic (f := f) h m red
  exact ⟨E, hE, hd, hbc⟩

-- For a stratum i provided by Generic.strata, apply this to the family over Z.
-- The comparison here is for further base changes of g.
variable {W Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y}

example (h : ProperSupport f.base M) (m : Coherent X.R M)
    (t : ∀ z, OnBase f M i z) (s : IsPullback j g f i) (q : ℕ) :
    BaseChange.CommutesUniversally g ((BaseChange.pull j).obj M) q :=
  (on_base h m t s).2.2.2.1 q
