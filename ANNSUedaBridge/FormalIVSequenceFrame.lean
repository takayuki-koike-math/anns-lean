module

public import ANNSUedaBridge.FormalIVAdicSequence
public import ANNSUedaBridge.FormalIVNakayama

/-! # ANNS IV.2.16. One local tuple generating all the finite stages -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

open Division Sequence
variable {T : StageSystem R}

namespace Sequence

abbrev readRow (T : StageSystem R) (j : ℕ) (s : I → Coherence.Sec (limit T) U) (i : I) :=
  read T j (s i)

omit [Fintype I] in
theorem cut_row (T : StageSystem R) (j : ℕ) (d : V ≤ U)
    (s : I → Coherence.Sec (limit T) U) :
    readRow T j (cutRow d s) = cutRow d (readRow T j s) :=
  funext fun i => DFunLike.congr_fun
    (congrArg (fun g => g.hom) ((leg T j).val.naturality (homOfLE d).op)) (s i)

theorem read_linear (T : StageSystem R) (j : ℕ) (s : I → Coherence.Sec (limit T) U)
    (c : I → Division.Fun R U) :
    read T j (linMap s c) = linMap (readRow T j s) c := by
  simp only [readRow,read,linear_apply,map_sum,map_smul]

theorem down_linear (T : StageSystem R) (d : n ≤ m) (s : I → Coherence.Sec (limit T) U)
    (c : I → Division.Fun R U) :
    (down T d).val.app (op U) (linMap (readRow T m s) c) = linMap (readRow T n s) c := by
  rw [← read_linear,read_down,read_linear]

end Sequence

namespace QuotientSystem
variable (a : QuotientSystem T)
include a

theorem frame {s : I → Coherence.Sec (limit T) U}
    (g : Spans (term T 0) (readRow T 0 s)) (n : ℕ) : Spans (term T n) (readRow T n s) := by
  apply (spans _).mpr
  intro y b z
  let d := Nat.zero_le n
  let f := atMap (down T d) y
  have := finite_stalk (a.coherent n).1 y
  have e : f.toAddMonoidHom ∘ vals (x := y) b (readRow T n s) = vals b (readRow T 0 s) := by
    funext i
    change atMap (down T d) y (atGerm _ b (read T n (s i))) = _
    rw [atGerm_map,read_down]
  have u (w) (q : f.toAddMonoidHom w = 0) :
      w ∈ (ideal R).atPoint y • (⊤ : Submodule (LocalRing R y) (At (term T n) y)) := by
    have v := (a.zero d y w).mp q
    rw [part,Nat.zero_add,pow_one] at v
    exact v
  have t := Scalar.row_lift (RingHom.id (LocalRing R y)) f.toAddMonoidHom
    (fun c w => map_smul f c w) surjective_id _ (adic_radical R y) u
    (s := vals (x := y) b (readRow T n s)) (by rw [e]; exact span_vals g b)
  apply (Submodule.mem_span_range_iff_exists_fun _).mp
  exact t.ge Submodule.mem_top

theorem local_frame (h : IsFormal R) (b : x ∈ U) :
    ∃ V : Opens R.space, V ≤ U ∧ x ∈ V ∧ Compact.Simultaneous h V ∧
      Framed (ideal R) V ∧ ∃ (r : ℕ) (s : Fin r → Coherence.Sec (limit T) V),
        Spans (term T 0) (readRow T 0 s) := by
  obtain ⟨V,i,v,q,e,r,z,g⟩ := frame_around h (a.coherent 0).1 b
  choose s p using fun j => a.lift_leg q 0 (z j)
  refine ⟨V,i,v,q,e,r,s,?_⟩
  rw [show readRow T 0 s = z from funext p]
  exact g

end QuotientSystem

end FormalModules

end ANNS.ChapterIV.SteinLimit
