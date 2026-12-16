module

public import ANNS.ChapterII.ContinuousAtlasSmoothClasses

/-! # ANNS II.3.87. Tensor products, duals and the forgetful isomorphism -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical ContDiff Manifold

namespace ANNS.ChapterII.ContinuousAtlas.Smooth
open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open SmoothExponentialSequence
attribute [local instance] has_ext

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {X : TopCat.{0}}
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] {ι κ τ : Type} {U : ι → Opens X}

variable {E}

def tensor (P Q : Presented E X) : Presented E X := by
  let c := P.val.atlas.cocycle
  let e := Q.val.atlas.cocycle
  let r : OrderedCech.Refinement (opens c) (common c e) := ⟨Prod.fst,fun _ ↦ inf_le_left⟩
  let s : OrderedCech.Refinement (opens e) (common c e) := ⟨Prod.snd,fun _ ↦ inf_le_right⟩
  refine ⟨tensorBundle P.val Q.val,?_⟩
  change SmoothTransitions E (tensorData c e)
  refine smooth_of_edges (pull (units E X).obj r 1 (smoothEdges P.property) +
    pull (units E X).obj s 1 (smoothEdges Q.property)) ?_
  change cm (common c e) (forgetUnits E X) 1 (_ + _) = _
  rw [map_add,cm_pull,cm_pull,forget_edges,forget_edges]
  rfl

def dual (P : Presented E X) : Presented E X := by
  refine ⟨dualBundle P.val,?_⟩
  change SmoothTransitions E (dualData P.val.atlas.cocycle)
  refine smooth_of_edges (-smoothEdges P.property) ?_
  change cm (opens P.val.atlas.cocycle) (forgetUnits E X) 1 (-_) = _
  rw [map_neg,forget_edges]
  rfl

variable [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X]

def smoothBundleClass (P : Presented E X) : Classes E X :=
  Quotient.mk (iso E X) P

variable (E X)

scoped instance smoothGroup : AddCommGroup (Classes E X) :=
  (classify E X).addCommGroup

def smoothAddEquiv : Classes E X ≃+ Hs (units E X) 1 :=
  (classify E X).addEquiv

def smoothChern : Classes E X ≃+ Hs (GX X ℤ) 2 :=
  (smoothAddEquiv E X).trans (deltaExp E X 0)

def forgetAddEquiv : Classes E X ≃+ LineClass.Lines X :=
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  (smoothChern E X).trans (chernAddEquiv X).symm

variable {E X}

theorem forgetAddEquiv_apply (P : Presented E X) :
    forgetAddEquiv E X (smoothBundleClass P) = bundleClass P.val := forgetEquiv_apply P

theorem smoothBundleClass_tensor (P Q : Presented E X) :
    smoothBundleClass (tensor P Q) = smoothBundleClass P + smoothBundleClass Q := by
  apply (forgetAddEquiv E X).injective
  rw [map_add,forgetAddEquiv_apply,forgetAddEquiv_apply,forgetAddEquiv_apply]
  exact bundleClass_tensor P.val Q.val

theorem smoothBundleClass_dual (P : Presented E X) :
    smoothBundleClass (dual P) = -smoothBundleClass P := by
  apply (forgetAddEquiv E X).injective
  rw [map_neg,forgetAddEquiv_apply,forgetAddEquiv_apply]
  exact bundleClass_dual P.val

theorem smoothChern_forget [ParacompactSpace X] (L : Classes E X) :
    chernAddEquiv X (forgetAddEquiv E X L) = smoothChern E X L :=
  (chernAddEquiv X).apply_symm_apply _

end ANNS.ChapterII.ContinuousAtlas.Smooth
