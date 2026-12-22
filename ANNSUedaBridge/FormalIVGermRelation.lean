module

public import ANNSUedaBridge.FormalIVPullCoherent
public import ANNSUedaBridge.FormalTensorRepresent

/-! # ANNS IV.2.16. Representing stalk relations on a smaller neighbourhood -/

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

open Division

theorem cutting_linear (d : V ≤ U) (s : I → Coherence.Sec M U)
    (v : I → Division.Fun R U) :
    Coherence.cut M d (linMap s v) = linMap (cutRow d s) (cutVec d v) := by
  change Oka.Transfer.rst M d (∑ i, v i • s i) = _
  rw [Oka.Transfer.rst_sum]
  exact Finset.sum_congr rfl fun i _ => Oka.Transfer.rst_smul M d (v i) (s i)

omit [Fintype I] in
theorem cut_twice (d : V ≤ U) (j : W ≤ V) (s : I → Coherence.Sec M U) :
    cutRow j (cutRow d s) = cutRow (j.trans d) s :=
  funext fun i => Oka.Transfer.rst_rst M j d (s i)

theorem local_relation (s : I → Coherence.Sec M U) (u : x ∈ U)
    (z : I → LocalRing R x) (p : equation u s z = 0) :
    ∃ (V : Opens R.space) (i : V ≤ U) (b : x ∈ V) (v : I → Division.Fun R V),
      coord b v = z ∧ linMap (cutRow i s) v = 0 := by
  obtain ⟨A,a,i,v,rfl⟩ := scalar_tuple_at u z
  let t := linMap (cutRow i s) v
  have e : atGerm M a t = atGerm M a 0 := (atGerm_sum_cut i a s v).trans
    (p.trans (map_zero _).symm)
  obtain ⟨B,b,j,l,g⟩ := TopCat.Presheaf.germ_eq (X := TopCat.of R.space)
    M.val.presheaf x a a t 0 e
  refine ⟨B,j.le.trans i,b,cutVec j.le v,coord_cut _ _ _,?_⟩
  have f : Coherence.cut M j.le t = 0 :=
    g.trans (Oka.Transfer.rst_zero M l.le)
  rw [← cut_twice,← cutting_linear]
  exact f

end FormalModules

end ANNS.ChapterIV.SteinLimit
