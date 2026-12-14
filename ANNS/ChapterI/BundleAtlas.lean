module

public import ANNS.ChapterI.CousinQuotient
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Algebra.Group.Action.Faithful

/-! # Extracting Cousin data from a genuine bundle atlas, ANNS I.7.26

The atlas consists of actual trivializations of a map E -> X. The cocycle
identity is derived from their compositions and faithfulness of the
structure-group action; it is not an atlas axiom.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Bundle Topology

namespace ANNS.CousinData

structure Atlas (ι X E G F : Type*) [TopologicalSpace X] [TopologicalSpace E]
    [Group G] [TopologicalSpace G] [TopologicalSpace F] [MulAction G F] (p : E → X) where
  trivialization : ι → Trivialization F p
  cover : ∀ x,∃ i,x ∈ (trivialization i).baseSet
  transition : ι → ι → X → G
  continuousOn_transition : ∀ i j,ContinuousOn (transition i j)
    ((trivialization i).baseSet ∩ (trivialization j).baseSet)
  transition_formula : ∀ i j x,x ∈ (trivialization i).baseSet →
    x ∈ (trivialization j).baseSet → ∀ v : F,
    trivialization i ((trivialization j).toOpenPartialHomeomorph.symm (x,v)) =
      (x,transition i j x • v)

namespace Atlas

variable {ι X E G F : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [Group G] [TopologicalSpace G] [TopologicalSpace F] [MulAction G F]
    {p : E → X} (A : Atlas ι X E G F p) [FaithfulSMul G F]

theorem cocycle_identity (i j k : ι) {x : X}
    (hi : x ∈ (A.trivialization i).baseSet) (hj : x ∈ (A.trivialization j).baseSet)
    (hk : x ∈ (A.trivialization k).baseSet) :
    A.transition i j x * A.transition j k x = A.transition i k x := by
  apply eq_of_smul_eq_smul (α := F)
  intro v
  rw [mul_smul]
  let z := (A.trivialization k).toOpenPartialHomeomorph.symm (x,v)
  have hz : p z = x := (A.trivialization k).proj_symm_apply' hk
  have hzj : z ∈ (A.trivialization j).source :=
    (A.trivialization j).mem_source.mpr (hz.symm ▸ hj)
  have hjk := A.transition_formula j k x hj hk v
  have hij := A.transition_formula i j x hi hj (A.transition j k x • v)
  have hik := A.transition_formula i k x hi hk v
  change A.trivialization j z = _ at hjk
  rw [← hjk] at hij
  have hcancel : (A.trivialization j).toOpenPartialHomeomorph.symm
      (A.trivialization j z) = z := (A.trivialization j).toPartialEquiv.left_inv hzj
  rw [hcancel] at hij
  exact congrArg Prod.snd (hij.symm.trans hik)

def cocycle : Cocycle ι X G where
  U i := (A.trivialization i).baseSet
  isOpen_U i := (A.trivialization i).open_baseSet
  cover := A.cover
  transition := A.transition
  continuousOn_transition := A.continuousOn_transition
  cocycle i j k _ hi hj hk := A.cocycle_identity i j k hi hj hk

def chartHomeomorph (i : ι) : (p ⁻¹' (A.trivialization i).baseSet) ≃ₜ
    (A.trivialization i).baseSet × F :=
  (A.trivialization i).preimageHomeomorph subset_rfl

def chartLift (i : ι) (z : (A.trivialization i).baseSet × F) : E :=
  ((A.chartHomeomorph i).symm z).1

omit [FaithfulSMul G F] in
theorem chartLift_projection (i : ι) (z : (A.trivialization i).baseSet × F) :
    p (A.chartLift i z) = z.1 := (A.trivialization i).proj_symm_apply' z.1.2

omit [FaithfulSMul G F] in
theorem continuous_chartLift (i : ι) : Continuous (A.chartLift i) :=
  continuous_subtypeVal.comp (A.chartHomeomorph i).symm.continuous

omit [FaithfulSMul G F] in
theorem isOpenMap_chartLift (i : ι) : IsOpenMap (A.chartLift i) := by
  have hopen : IsOpen (p ⁻¹' (A.trivialization i).baseSet) := by
    rw [← (A.trivialization i).source_eq]
    exact (A.trivialization i).open_source
  exact hopen.isOpenMap_subtypeVal.comp (A.chartHomeomorph i).symm.isOpenMap

def gluingMap : C(A.cocycle.ChartSpace (F := F),E) :=
  ⟨fun a ↦ A.chartLift a.1 a.2,continuous_sigma A.continuous_chartLift⟩

theorem gluingMap_surjective : Function.Surjective A.gluingMap := by
  intro z
  obtain ⟨i,hi⟩ := A.cover (p z)
  exact ⟨⟨i,A.chartHomeomorph i ⟨z,hi⟩⟩,
    congrArg Subtype.val ((A.chartHomeomorph i).symm_apply_apply ⟨z,hi⟩)⟩

theorem isQuotientMap_gluingMap : IsQuotientMap A.gluingMap :=
  (isOpenMap_sigma.mpr A.isOpenMap_chartLift).isQuotientMap
    A.gluingMap.continuous A.gluingMap_surjective

theorem gluingMap_eq_iff (a b : A.cocycle.ChartSpace (F := F)) :
    A.gluingMap a = A.gluingMap b ↔ A.cocycle.gluingRelation a b := by
  rcases a with ⟨i,⟨⟨x,hi⟩,v⟩⟩
  rcases b with ⟨j,⟨⟨y,hj⟩,w⟩⟩
  constructor
  · intro h
    have hxy : x=y := by
      have hp := congrArg p h
      change p (A.chartLift i (⟨x,hi⟩,v)) = p (A.chartLift j (⟨y,hj⟩,w)) at hp
      simpa only [A.chartLift_projection] using hp
    subst y
    refine ⟨rfl,?_⟩
    have he := congrArg (fun z ↦ (A.trivialization i z).2) h
    change (A.trivialization i ((A.trivialization i).toOpenPartialHomeomorph.symm (x,v))).2 =
      (A.trivialization i ((A.trivialization j).toOpenPartialHomeomorph.symm (x,w))).2 at he
    rw [(A.trivialization i).apply_symm_apply' hi,A.transition_formula i j x hi hj w] at he
    exact he
  · rintro ⟨hxy,hvw⟩
    change x=y at hxy
    subst y
    have hzi : A.chartLift i (⟨x,hi⟩,v) ∈ (A.trivialization i).source :=
      (A.trivialization i).mem_source.mpr ((A.chartLift_projection i _).symm ▸ hi)
    have hzj : A.chartLift j (⟨x,hj⟩,w) ∈ (A.trivialization i).source :=
      (A.trivialization i).mem_source.mpr ((A.chartLift_projection j _).symm ▸ hi)
    apply (A.trivialization i).toOpenPartialHomeomorph.injOn hzi hzj
    change A.trivialization i ((A.trivialization i).toOpenPartialHomeomorph.symm (x,v)) =
      A.trivialization i ((A.trivialization j).toOpenPartialHomeomorph.symm (x,w))
    rw [(A.trivialization i).apply_symm_apply' hi,A.transition_formula i j x hi hj w]
    exact Prod.ext rfl hvw

variable [ContinuousSMul G F]

/-- Extracting the transition datum and gluing it reconstructs the original bundle. -/
def reconstructedHomeomorph : A.cocycle.TotalSpace (F := F) ≃ₜ E :=
  A.cocycle.quotientHomeomorph.symm.trans
    ((Homeomorph.Quotient.congrRight (fun a b ↦
      (A.cocycle.gluingSetoid_rel a b).trans (A.gluingMap_eq_iff a b).symm)).trans
      A.isQuotientMap_gluingMap.homeomorph)

theorem reconstructedHomeomorph_gluingMap (a : A.cocycle.ChartSpace (F := F)) :
    A.reconstructedHomeomorph (A.cocycle.gluingMap a) = A.gluingMap a := by
  change A.reconstructedHomeomorph (A.cocycle.quotientHomeomorph (Quotient.mk _ a)) = _
  simp only [reconstructedHomeomorph,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  rfl

theorem reconstructedHomeomorph_projection (z : A.cocycle.TotalSpace (F := F)) :
    p (A.reconstructedHomeomorph z) = A.cocycle.projection z := by
  obtain ⟨a,rfl⟩ := A.cocycle.gluingMap_surjective z
  rw [A.reconstructedHomeomorph_gluingMap]
  exact A.chartLift_projection _ _

end Atlas
end ANNS.CousinData
