module

public import ANNS.ChapterIII.ParallelResolve

/-! # ANNS III.2.71–72. A disjoint open cover criterion and the reduction to each dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R T S L G : LocRingSpC} {ι : Type} {n k : ℕ}
variable {π : T ⟶ R} {Z : Set R.space}

attribute [local instance] Family.open_enter
variable (P : Family ι R) (Q : Family ι S)

open OpenRestriction OpenRestriction.Levels
open AnalyticGeometry.Codimension

theorem Resolvable.pull (a : Resolvable R) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] : Resolvable T := by
  obtain ⟨G,π,b,⟨t⟩⟩ := a
  obtain ⟨S,ρ,⟨D⟩⟩ := inverse_image i π
  obtain ⟨u,_⟩ := pull_singular D t
  refine ⟨S,ρ,?_,⟨u⟩⟩
  rw [← SingularLocus.preimage_open i]
  exact simple_square D b

theorem Resolved.pull (a : Resolved R) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] : Resolved T := by
  obtain ⟨G,π,k,m,_⟩ := show Resolved R from a
  exact (a.witness.pull i).complete (space_out i m.target)
    (ReducedFunctions.reduced_open i m.targetReduced)

theorem Family.resolve_iff [Countable ι] (a : P.Partition)
    (h : IsComplexSpace R) (hr : Reduced R) :
    Resolved R ↔ ∀ i, Resolved (P.obj i) := by
  constructor
  · intro b i
    let _ := a.opened i
    exact b.pull (P.proj i)
  intro c
  exact P.resolve a h hr fun i => (c i).witness

theorem locally_constant (d : Weil.ConstantDim R) : IsLocallyConstant (ambient R) := by
  intro A
  exact d (natDim ⁻¹' A)

def dimensionPart (d : Weil.ConstantDim R) (n : ℕ) : Opens R.space :=
  region (locally_constant d) n

theorem dimension_part (d : Weil.ConstantDim R) (n : ℕ)
    (x : (R.restrict (dimensionPart d n)).space) :
    ambient (R.restrict (dimensionPart d n)) x = n := by
  have he : ambient R ((inclusion R (dimensionPart d n)).val.base x) = n := x.property
  unfold ambient at *
  rw [← Dimension.open_eq (inclusion R (dimensionPart d n)) x]
  exact he

theorem dimension_iff (h : IsComplexSpace R) (hr : Reduced R) (d : Weil.ConstantDim R) :
    Resolved R ↔ ∀ n, Resolved (R.restrict (dimensionPart d n)) :=
  (fibres (locally_constant d)).resolve_iff (partition _) h hr

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
