module

public import ANNS.ChapterIII.FiniteExceptionalSets
public import ANNS.ChapterIII.ConnectedComplement
public import ANNS.ChapterIII.PureByBranches

/-! # ANNS III.2.70. A dense irreducible open submanifold avoiding any proper analytic subset. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension


theorem manifold_of_open (h : IsComplexSpace R) (hr : Reduced R)
    (hu : (U : Set R.space) ⊆ regularSet R) : IsComplexManifold (R.restrict U) := by
  let := h.hausdorff
  let := h.countable
  refine ⟨inferInstanceAs (T2Space U),inferInstanceAs (SecondCountableTopology U),?_⟩
  intro p
  obtain ⟨n,hn⟩ := hu p.property
  exact ⟨n,ModeledAt.of_open (inclusion R U) (hn.ofIsoAt (Reduction.fixed hr)
    ((Reduction.topology R).apply_symm_apply p.val))⟩

theorem dense_regular (h : IsComplexSpace R) (hr : Reduced R)
    (hi : Branches.GloballyIrreducible R) (ha : AnalyticSubset R A) (hne : A ≠ univ) :
    ∃ U : Opens R.space, (U : Set R.space) ⊆ Aᶜ ∧ Dense (U : Set R.space) ∧
      IsComplexManifold (R.restrict U) ∧ Branches.GloballyIrreducible (R.restrict U) := by
  have hc := (irreducible_iff_connected h).mp hi
  have hd := regularSet_dense h
  have hn : ¬ regularSet R ⊆ A := fun e ↦
    hne (eq_univ_of_forall (fun x ↦ closure_minimal e (analytic_closed ha) (hd x)))
  have hd' := complement_dense h subset_rfl (regularSet_open R) hc.isPreconnected ha hn
  have hc' := complement_connected h subset_rfl (regularSet_open R) hc.isPreconnected ha hn
  let U : Opens R.space := ⟨regularSet R \ A,(regularSet_open R).sdiff (analytic_closed ha)⟩
  have hm := manifold_of_open h hr (U := U) sdiff_subset
  refine ⟨U,fun _ hx ↦ hx.2,fun x ↦ closure_minimal hd' isClosed_closure (hd x),hm,?_⟩
  rw [irreducible_iff_connected (example_2_31_i hm),manifold_regular hm]
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hc'
  exact isConnected_univ (α := U)

theorem irred_closure {E : Set R.space} (hi : Components.Irreducible R E) :
    Components.Irreducible R (closure E) := by
  refine ⟨hi.1.mono subset_closure,fun U V hu hv he ↦ ?_⟩
  exact (hi.2 _ _ hu hv (subset_closure.trans he)).imp
    (fun h ↦ closure_minimal h (analytic_closed hu)) (fun h ↦ closure_minimal h (analytic_closed hv))

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
