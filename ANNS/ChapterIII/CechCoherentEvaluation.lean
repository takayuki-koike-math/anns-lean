module

public import ANNS.ChapterIII.CoherentSectionSystem

/-! # ANNS III.2.161, (218). Continuous evaluations on coherent modules over a thickening -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology

open Oka Oka.Grauert Oka.Stein Oka.Transfer Oka.AnalyticSheaf
open Oka.Grauert.AnalyticSpace Oka.Grauert.Cut
open Set Filter
open scoped Topology
variable {X Y Z : AnalyticSpace} {M N : SheafOfModules.{0} X.R}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]
open scoped Oka.Grauert.Cut.Charts



namespace Source

theorem eval_coefficient (C : Source X U) (x : U) (z : C.E) :
    X.A.ev x (X.T.map U (C.coeff z)) =
      C.P.A.ev ⟨C.arrow.base x,(Open.up_mem U x).mp (C.domain x.property)⟩ z := by
  rw [← C.read_arrow]
  let y : pre C.arrow.base C.D := ⟨x,(Open.up_mem U x).mp (C.domain x.property)⟩
  unfold read
  rw [RingHom.comp_apply, X.T.map_res]
  refine (X.A.res C.domain x _).trans ?_
  exact (congrArg ((onOpen X.A U).ev y) (C.arrow.lift.square C.D z)).trans (C.arrow.hol.ev z y)

theorem continuous_evaluation (C : Source X U) (x : U) :
    Continuous (fun z : C.E => X.A.ev x (X.T.map U (C.coeff z))) := by
  simp only [eval_coefficient]
  exact Charts.cont_ev _

end Source

theorem local_evaluation (P : Presentation M U) (x : U) (f : Sec M U →+ ℂ)
    (hf : ∀ (a : Coeff X.R U) (s : Sec M U),
      f (a • s) = X.A.ev x (X.T.map U a) * f s) :
    let _ := P.H.t
    Continuous f := by
  let _ := P.H.t
  apply P.isQuotient.continuous_iff.mpr
  change Continuous (fun b : P.E => f (∑ i, P.source.coeff (b i) • P.s i))
  simp only [map_sum,hf]
  exact continuous_finsetSum _ fun i _ =>
    ((P.source.continuous_evaluation x).comp (continuous_apply i)).mul continuous_const

theorem continuous_evaluation (D : System M) (x : X)
    (f : ∀ W : Opens X, x ∈ W → Sec M W →+ ℂ)
    (hf : ∀ W hx (a : Coeff X.R W) (s : Sec M W),
      f W hx (a • s) = X.A.ev ⟨x,hx⟩ (X.T.map W a) * f W hx s)
    (hr : ∀ V W (i : V ≤ W) (h : x ∈ V) s, f V h (rst M i s) = f W (i h) s)
    (hx : x ∈ U) :
    let _ := D.topology U
    Continuous (f U hx) := by
  let _ := D.topology U
  obtain ⟨i,h⟩ := (D U).covers x hx
  let _ := ((D U).model i).H.t
  have k := (local_evaluation ((D U).model i) ⟨x,h⟩ (f _ h) (hf _ _)).comp ((D U).project i)
  exact k.congr fun s => hr _ U _ h s

end ANNS.ChapterIII.SectionTopology
