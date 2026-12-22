module

public import ANNS.ChapterIII.ParallelProjection

/-! # ANNS III.2.71–72. Desingularization with simple total transform along a clopen partition -/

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

/-- The geometric witnesses before the automatic properness and finiteness conclusions. -/
def Resolvable (R : LocRingSpC) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R),
    Simple T (π.val.base ⁻¹' singular R) ∧ Nonempty (Tower π (singular R))

/-- All the conclusions, including the stronger simple total transform. -/
def Resolved (R : LocRingSpC) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ Over π (singular R) ∧
    IsoOver π (smoothOpen R) ∧ Simple T (π.val.base ⁻¹' singular R) ∧
    ∃ t : Tower π (singular R), ∀ U : Opens R.space,
      IsCompact (closure (U : Set R.space)) →
        {k : ℕ | ¬ IsoOver (t.edge k) (preOpen (t.initial k) U)}.Finite

theorem Resolvable.complete (b : Resolvable R) (h : IsComplexSpace R) (hr : Reduced R) :
    Resolved R := by
  obtain ⟨T,π,a,⟨t⟩⟩ := b
  have m := t.modification (SingularLocus.analytic h) (dense_outside h hr)
  exact ⟨T,π,a.1.1.1,m,iso_regular m,a,t,fun _ hu => t.locally_finite hu⟩

theorem Resolved.witness (b : Resolved R) : Resolvable R := by
  obtain ⟨T,π,_,_,_,a,t,_⟩ := b
  exact ⟨T,π,a,⟨t⟩⟩

theorem Resolved.input (b : Resolved R) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ Nonempty (Tower π (singular R)) := by
  obtain ⟨T,π,k,_,_,_,t,_⟩ := b
  exact ⟨T,π,k,⟨t⟩⟩

theorem of_finite (b : Monomial.Separation.FiniteResolution R) : Resolvable R := by
  obtain ⟨T,π,_,_,_,a,_,t,_⟩ := b
  exact ⟨T,π,a,⟨t⟩⟩

theorem Family.resolve [Countable ι] (a : P.Partition) (h : IsComplexSpace R) (hr : Reduced R)
    (b : ∀ i, Resolvable (P.obj i)) : Resolved R := by
  choose X g hs ht using b
  let C : Family ι R := ⟨X,fun i => g i ≫ P.proj i⟩
  apply Resolvable.complete _ h hr
  refine ⟨C.total,C.toBase P g,C.simple_on P g ?_,
    C.tower_on P g a h hr (SingularLocus.analytic h) (dense_outside h hr) ?_⟩
  · intro i
    let _ := a.opened i
    rw [SingularLocus.preimage_open]
    exact hs i
  intro i
  let _ := a.opened i
  rw [SingularLocus.preimage_open]
  exact ht i

theorem resolve_fibres [Countable ι] (h : IsComplexSpace R) (hr : Reduced R)
    {b : R.space → ι} (hb : IsLocallyConstant b)
    (a : ∀ i, Resolvable (R.restrict (region hb i))) : Resolved R :=
  (fibres hb).resolve (partition hb) h hr a

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
