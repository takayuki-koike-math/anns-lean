module

public import ANNS.ChapterIII.CoherentSectionSystem
public import Oka.NormalizeWeakCoherence
public import Oka.NormalizeDefect

/-! # ANNS III.2.157. Evaluation of the coherent weak sheaf on the regular locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge.Singular

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)
open Oka.Grauert.AnalyticSpace
open scoped ANNS.ChapterIII.SectionTopology

open Oka.Grauert.Normalize Oka.Grauert.Cut ANNS.ChapterIII.SectionTopology
open scoped Oka.Grauert.Cut.Charts

theorem coeff_value (C : Source (ofReduced a) U) (x : U) (z : C.E) :
    A.ev x (C.coeff z) =
      C.P.A.ev ⟨C.arrow.base x,(Open.up_mem U x).mp (C.domain x.property)⟩ z := by
  rw [← C.read_arrow]
  let y : pre C.arrow.base C.D := ⟨x,(Open.up_mem U x).mp (C.domain x.property)⟩
  refine (A.res C.domain x (pull C.arrow.lift.σ C.D z)).trans ?_
  exact (congrArg ((onOpen A U).ev y) (C.arrow.lift.square C.D z)).trans (C.arrow.hol.ev z y)

theorem continuous_coeff_value (C : Source (ofReduced a) U) (x : U) :
    Continuous (fun z : C.E => A.ev x (C.coeff z)) := by
  simp only [coeff_value]
  exact Charts.cont_ev _

abbrev weak (a : Atlas A) : SheafOfModules.{0} (ofReduced a).R := weakModule a

def sample (x : regularPart A U) : Sec (weak a) U →+ ℂ where
  toFun s := (show weakSections A U from s).val x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sample_res (i : V ≤ U) (x : regularPart A V) (s : Sec (weak a) U) :
    sample a x (rst _ i s) = sample a ⟨x.val,i x.property.1,x.property.2⟩ s := rfl

theorem sample_smul (x : regularPart A U) (z : Coeff (ofReduced a).R U) (s : Sec (weak a) U) :
    sample a x (z • s) = A.ev ⟨x.val,x.property.1⟩ z * sample a x s :=
  weak_action a z s x

theorem sample_local (P : SectionTopology.Presentation (X := ofReduced a) (weak a) U)
    (x : regularPart A U) :
    let _ := P.H.t
    Continuous (sample a x) := by
  let _ := P.H.t
  apply P.isQuotient.continuous_iff.mpr
  change Continuous (fun b : P.E => sample a x (∑ i, P.source.coeff (b i) • P.s i))
  simp only [map_sum,sample_smul]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_coeff_value a P.source ⟨x.val,x.property.1⟩).comp (continuous_apply i)).mul
      continuous_const

theorem continuous_sample (D : System (X := ofReduced a) (weak a))
    (x : regularPart A U) :
    let _ := D.topology U
    Continuous (sample a x) := by
  let _ := D.topology U
  obtain ⟨i,h⟩ := (D U).covers _ x.property.1
  let y : regularPart A ((D U).A i) := ⟨x.val,h,x.property.2⟩
  let _ := ((D U).model i).H.t
  exact (sample_local a ((D U).model i) y).comp ((D U).project i)

end ANNS.ChapterIII.Bumping.Runge.Singular


