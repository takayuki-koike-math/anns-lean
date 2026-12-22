module

public import ANNS.ChapterIII.SingularClosed

/-! # ANNS III.2.166. The topology on the structure sheaf of a reduced complex space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2020000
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

variable (D : System (X := ofReduced a) (unitSheaf a))

/-- On the regular locus, evaluation factors through the weak sheaf. -/
theorem continuous_value (x : regularPart A U) :
    let _ := D.topology U
    Continuous (fun s : Sec (unitSheaf a) U => (sections a U s).val ⟨x.val,x.property.1⟩) := by
  let W : System (X := ofReduced a) (weak a) := system (weak_coherent a)
  let _ := D.topology U
  let _ := W.topology U
  exact ((continuous_sample a W x).comp (D.continuous_action W (embed a) U)).congr
    (fun s => embed_value a s x)

theorem section_graph (U : Opens X) :
    let _ := D.topology U
    IsClosed (((sections a U).toLinearMap.restrictScalars ℝ).graph :
      Set (Sec (unitSheaf a) U × space a U)) := by
  let _ := D.topology U
  have e : (((sections a U).toLinearMap.restrictScalars ℝ).graph :
      Set (Sec (unitSheaf a) U × space a U)) =
      ⋂ x : regularPart A U, {p | (sections a U p.1).val ⟨x.val,x.property.1⟩ =
        p.2.val ⟨x.val,x.property.1⟩} := by
    ext p
    simp only [SetLike.mem_coe,LinearMap.mem_graph_iff,mem_iInter,mem_ofPred_eq]
    change p.2 = sections a U p.1 ↔ _
    refine ⟨fun h x => by rw [h],fun h => ?_⟩
    have t : Dense ((Subtype.val : U → X) ⁻¹' reg A) :=
      (dense_reg a).preimage U.isOpen.isOpenMap_subtypeVal
    have l : EqOn (sections a U p.1).val p.2.val ((Subtype.val : U → X) ⁻¹' reg A) :=
      fun y hy => h ⟨y.val,y.property,hy⟩
    exact Subtype.ext (ContinuousMap.ext fun x =>
      (l.closure (sections a U p.1).val.continuous p.2.val.continuous (t x)).symm)
  rw [e]
  apply isClosed_iInter
  intro x
  exact isClosed_eq ((continuous_value a D x).comp continuous_fst)
    ((continuous_eval_const (⟨x.val,x.property.1⟩ : U)).comp
      (continuous_subtypeVal.comp continuous_snd))

/-- The quotient topology constructed from any system of local presentations
    is exactly compact convergence. No normality hypothesis is needed. -/
theorem compact_open (U : Opens X) :
    let _ := D.topology U
    IsHomeomorph (sections a U) := by
  let _ := D.metric U
  obtain ⟨_,_,_,_,_,_,_⟩ := D.properties U
  obtain ⟨_,_,_,_,_,_⟩ := frechet a U
  let u := (sections a U).toLinearMap.restrictScalars ℝ
  let : ContinuousSMul ℝ ↥(space a U) := IsScalarTower.continuousSMul ℂ
  have m := ANNS.FrechetClosedGraph.continuous_of_graph_closed
    (E := Sec (unitSheaf a) U) (F := ↥(space a U)) u
  have c : Continuous u := m (section_graph a D U)
  let v : Sec (unitSheaf a) U →L[ℝ] ↥(space a U) := ⟨u,c⟩
  have q := ANNS.FrechetOpen.isOpenMap_frechet
    (E := Sec (unitSheaf a) U) (F := ↥(space a U)) v (sections a U).surjective
  exact ⟨c,q,(sections a U).bijective⟩

end ANNS.ChapterIII.Bumping.Runge.Singular

