module

public import ANNSUedaBridge.FormalIVFinitePreimage
public import ANNSUedaBridge.FormalIVGermRelation
public import ANNSUedaBridge.FormalIVSectionRings
public import ANNSUedaBridge.FormalTensorDense

/-! # ANNS IV.2.16. Uniformly controlling the relations coming from a fixed neighbourhood -/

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

/-- The submodule of vectors over B(K) whose images on the interior
are relations is finite. Its generators suffice for every relation
originally defined on U. -/
theorem finite_relators (h : IsFormal R) (b : x ∈ U) (s : I → Coherence.Sec M U) :
    ∃ (V : Opens R.space) (d : V ≤ U), x ∈ V ∧
      ∃ (k : ℕ) (r : Fin k → I → Division.Fun R V),
        (∀ j, linMap (cutRow d s) (r j) = 0) ∧
        ∀ (y : R.space) (v : y ∈ V) (f : I → Division.Fun R U), linMap s f = 0 →
          coord (d v) f ∈ Submodule.span (LocalRing R y) (Set.range (cols v r)) := by
  obtain ⟨K,t,u,i⟩ := Compact.small h b
  have : IsNoetherianRing (Compact.B R K) := t.noetherian
  let V := Compact.insideOpen K
  let j : (V : Set R.space) ⊆ K := interior_subset
  let d : V ≤ U := j.trans i
  let θ := Compact.toOpen h j
  let p := Compact.toCompact (R := R) i
  let L := LinearMap.ker (linMap (cutRow d s) (A := Division.Fun R V))
  obtain ⟨k,r,a,c⟩ := finite_preimage θ L
  refine ⟨V,d,u,k,fun j => θ ∘ r j,fun j => a j,?_⟩
  intro y v f e
  have w : θ ∘ (p ∘ f) = cutVec d f :=
    funext fun l => Compact.toOpen_toCompact h i j (f l)
  have z : θ ∘ (p ∘ f) ∈ L := by
    rw [w,LinearMap.mem_ker,← cutting_linear,e]
    exact Oka.Transfer.rst_zero _ _
  have l := c _ z
  rw [w] at l
  rw [← coord_cut d v]
  exact coord_span (r := fun j => θ ∘ r j) v l

end FormalModules

end ANNS.ChapterIV.SteinLimit
