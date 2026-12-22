module

public import ANNSUedaBridge.FormalIVSteinRelation
public import ANNSUedaBridge.FormalIVLiftRelations
public import ANNSUedaBridge.FormalIVScalarRelations

/-! # ANNS IV.2.16. Approximating relations of finite order by true formal relations -/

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

namespace QuotientSystem
variable {h : IsFormal R} (a : QuotientSystem T) {s : I → Coherence.Sec (limit T) U}

include a

/-- The submodule L can be any module containing the germs of all
relations defined on U. The order n is chosen after L and U. -/
theorem approximate (u : Compact.Simultaneous h U) (e : Framed (ideal R) U)
    (g : Spans (term T 0) (readRow T 0 s)) (b : x ∈ U)
    {L : Submodule (LocalRing R x) (I → LocalRing R x)}
    (l : ∀ f : I → Division.Fun R U, linMap s f = 0 → coord b f ∈ L)
    (n : ℕ) {z : I → LocalRing R x}
    (w : equation b (readRow T n s) z = 0) :
    z ∈ L ⊔ part ((ideal R).atPoint x) (I → LocalRing R x) n := by
  let D := thick (ideal R) n
  let p := Compact.place R n x
  let Z := term T n
  let := pointModule D.object (restrictModule D Z) p
  let t := readRow T n s
  obtain ⟨J,y,r,i,q⟩ := stein_relation (R := D.object) (U := D.pre U)
    (x := p) (M := restrictModule D Z) (h.finite n) (u n)
    (stage_coherent h (a.coherent n) n) (pullRow D t) b
  obtain ⟨f,d,rfl⟩ := a.lift_relations u e g r i
  have v : equation (R := D.object) (B := D.pre U) (x := p) (M := restrictModule D Z)
      b (pullRow D t) (scalarAt D p ∘ z) = 0 := by
    rw [equation,pull_vals,← Scalar.row_map (scalarAt D p) _ (pointUnit_smul D Z p)]
    exact (congrArg (pointUnit D Z p) w).trans (map_zero _)
  obtain ⟨c,r⟩ := q _ v
  rw [pull_cols] at r
  obtain ⟨v,hv,pr⟩ := Scalar.lift_combination (scalarAt D p) (D.germRestrict_surjective p)
    (cols (x := x) b f) z c r
  have iL : Submodule.span (LocalRing R x) (Set.range (cols b f)) ≤ L :=
    Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact l _ (d j))
  let v' : I → LocalRing R x := v
  refine Submodule.mem_sup.mpr ⟨v',iL hv,z-v',(mem_part _).mpr ?_,add_sub_cancel _ _⟩
  intro j
  have k : RingHom.ker (scalarAt D p) = (ideal R).atPoint x ^ (n+1) :=
    (D.germRestrict_ker p).trans (power_at (ideal R) (n+1) x)
  rw [← k]
  exact pr j

end QuotientSystem

end FormalModules

end ANNS.ChapterIV.SteinLimit
