module

public import ANNS.ChapterIII.WeakCompactLimit
public import ANNS.ChapterIII.WeakSectionEvaluation
public import ANNS.ChapterIII.BumpFrechet
public import ANNS.ChapterI.FrechetClosedGraph

/-! # ANNS III.2.157. The graph of the weak section attached to a compact limit -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2080000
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

attribute [local instance] localCompact

abbrev limits (a : Atlas A) (U : Opens X) : Submodule ℝ C(U,ℂ) :=
  (space a U).topologicalClosure.restrictScalars ℝ

theorem ext_sample {s t : Sec (weak a) U}
    (h : ∀ x, sample a x s = sample a x t) : s = t :=
  Subtype.ext (funext h)

def readLimit (f : limits a U) : Sec (weak a) U :=
  (show weakSections A U from ⟨fun x => f.val ⟨x.val,x.property.1⟩,
    extend f.val,weak_closure f.property,fun x => (extend_val f.val ⟨x.val,x.property.1⟩).symm⟩)

theorem read_value (f : limits a U) (x : regularPart A U) :
    sample a x (readLimit a f) = f.val ⟨x.val,x.property.1⟩ := rfl

def toWeakLimit (U : Opens X) : limits a U →ₗ[ℝ] Sec (weak a) U where
  toFun := readLimit a
  map_add' f g := rfl
  map_smul' r f := by
    apply ext_sample a
    intro x
    change sample a x (readLimit a (r • f)) =
      sample a x ((ρ (ofReduced a).R (le_top (a := U)) ((ofReduced a).scalars r)) •
        readLimit a f)
    rw [read_value,sample_smul,read_value]
    change r • f.val ⟨x.val,x.property.1⟩ =
      A.ev ⟨x.val,x.property.1⟩ (ρ A.R le_top (a.scalars r)) * f.val ⟨x.val,x.property.1⟩
    rw [A.res,a.ev_scalars,Complex.real_smul]

variable (D : System (X := ofReduced a) (weak a))

theorem graph (U : Opens X) :
    let _ := D.topology U
    IsClosed ((toWeakLimit a U).graph : Set (limits a U × Sec (weak a) U)) := by
  let _ := D.topology U
  have e : ((toWeakLimit a U).graph : Set (limits a U × Sec (weak a) U)) =
      ⋂ x : regularPart A U, {p | sample a x p.2 = p.1.val ⟨x.val,x.property.1⟩} := by
    ext p
    simp only [SetLike.mem_coe,LinearMap.mem_graph_iff,mem_iInter,mem_ofPred_eq]
    exact ⟨fun h x => congrArg (sample a x) h,fun h => ext_sample a (t := (toWeakLimit a U) p.1) (fun x => h x)⟩
  rw [e]
  apply isClosed_iInter
  intro x
  exact isClosed_eq ((continuous_sample a D x).comp continuous_snd)
    ((continuous_eval_const (⟨x.val,x.property.1⟩ : U)).comp
      (continuous_subtypeVal.comp continuous_fst))

theorem continuous_read (U : Opens X) :
    let _ := D.topology U
    Continuous (toWeakLimit a U) := by
  let _ := D.metric U
  obtain ⟨_,_,_,_,_,_,_⟩ := D.properties U
  let _ := uniform_function ↥U
  let : IsUniformAddGroup (limits a U) := (limits a U).toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology (limits a U) :=
    Topology.IsInducing.firstCountableTopology (f := (limits a U).subtype) .subtypeVal
  let : CompleteSpace (limits a U) := (space a U).isClosed_topologicalClosure.completeSpace_coe
  have h := ANNS.FrechetClosedGraph.continuous_of_graph_closed
    (E := ↥(limits a U)) (F := Sec (weak a) U) (toWeakLimit a U)
  apply h
  exact graph a D U

end ANNS.ChapterIII.Bumping.Runge.Singular

