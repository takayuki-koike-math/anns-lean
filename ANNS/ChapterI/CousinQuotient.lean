module

public import ANNS.ChapterI.CousinData
public import Mathlib.Topology.ContinuousMap.Basic

/-! # The literal topological gluing quotient in ANNS I.7.26

The disjoint union of U_i x F maps openly and surjectively to the bundle
constructed from Cousin data. Its fiber relation is exactly the gluing
relation in ANNS, so its quotient topology gives the same total space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Bundle Topology

namespace ANNS.CousinData.Cocycle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (c : Cocycle ι X G)

abbrev ChartSpace := Σ i : ι,c.U i × F

def chartHomeomorph (i : ι) : (c.projection (F := F) ⁻¹' c.U i) ≃ₜ c.U i × F :=
  (c.localTrivialization i).preimageHomeomorph (by intro x hx; exact hx)

def chartLift (i : ι) (p : c.U i × F) : c.TotalSpace (F := F) :=
  ((c.chartHomeomorph (F := F) i).symm p).1

theorem chartLift_formula (i : ι) (p : c.U i × F) :
    c.chartLift i p = ⟨p.1,c.transition ((c.core (F := F)).indexAt p.1) i p.1 • p.2⟩ := by
  rfl

theorem chartLift_projection (i : ι) (p : c.U i × F) :
    c.projection (c.chartLift i p) = p.1 := rfl

theorem chartLift_transition (i j : ι) {x : X} (hi : x ∈ c.U i) (hj : x ∈ c.U j)
    (v : F) : c.localTrivialization i (c.chartLift j (⟨x,hj⟩,v)) =
      (x,c.transition i j x • v) :=
  c.localTrivialization_transition i j hi hj v

theorem continuous_chartLift (i : ι) : Continuous (c.chartLift (F := F) i) :=
  continuous_subtypeVal.comp (c.chartHomeomorph i).symm.continuous

theorem isOpenMap_chartLift (i : ι) : IsOpenMap (c.chartLift (F := F) i) :=
  ((c.isOpen_U i).preimage c.continuous_projection).isOpenMap_subtypeVal.comp
    (c.chartHomeomorph i).symm.isOpenMap

def gluingMap : C(c.ChartSpace (F := F),c.TotalSpace (F := F)) :=
  ⟨fun p ↦ c.chartLift p.1 p.2,continuous_sigma (c.continuous_chartLift)⟩

theorem gluingMap_surjective : Function.Surjective (c.gluingMap (F := F)) := by
  intro z
  obtain ⟨i,hi⟩ := c.cover z.proj
  refine ⟨⟨i,c.chartHomeomorph i ⟨z,hi⟩⟩,?_⟩
  exact congrArg Subtype.val ((c.chartHomeomorph i).symm_apply_apply ⟨z,hi⟩)

theorem isOpenMap_gluingMap : IsOpenMap (c.gluingMap (F := F)) :=
  isOpenMap_sigma.mpr (c.isOpenMap_chartLift)

theorem isQuotientMap_gluingMap : IsQuotientMap (c.gluingMap (F := F)) :=
  c.isOpenMap_gluingMap.isQuotientMap c.gluingMap.continuous c.gluingMap_surjective

def gluingRelation (a b : c.ChartSpace (F := F)) : Prop :=
  (a.2.1 : X) = b.2.1 ∧ a.2.2 = c.transition a.1 b.1 b.2.1 • b.2.2

theorem gluingMap_eq_iff (a b : c.ChartSpace (F := F)) :
    c.gluingMap a = c.gluingMap b ↔ c.gluingRelation a b := by
  rcases a with ⟨i,⟨⟨x,hi⟩,v⟩⟩
  rcases b with ⟨j,⟨⟨y,hj⟩,w⟩⟩
  constructor
  · intro h
    have hxy : x = y := congrArg c.projection h
    subst y
    refine ⟨rfl,?_⟩
    have he := congrArg (fun z ↦ (c.localTrivialization i z).2) h
    change (c.localTrivialization i (c.chartLift i (⟨x,hi⟩,v))).2 =
      (c.localTrivialization i (c.chartLift j (⟨x,hj⟩,w))).2 at he
    rw [c.chartLift_transition i i hi hi,c.chartLift_transition i j hi hj,
      c.transition_self i hi,one_smul] at he
    exact he
  · rintro ⟨hxy,hvw⟩
    change x = y at hxy
    subst y
    change v = c.transition i j x • w at hvw
    change c.chartLift i (⟨x,hi⟩,v) = c.chartLift j (⟨x,hj⟩,w)
    rw [c.chartLift_formula,c.chartLift_formula,hvw,← mul_smul,
      c.cocycle _ i j x ((c.core (F := F)).mem_baseSet_at x) hi hj]

def gluingSetoid : Setoid (c.ChartSpace (F := F)) := Setoid.ker c.gluingMap

theorem gluingSetoid_rel (a b : c.ChartSpace (F := F)) :
    c.gluingSetoid a b ↔ c.gluingRelation a b := c.gluingMap_eq_iff a b

/-- The quotient has the quotient topology and is homeomorphic to the actual bundle. -/
def quotientHomeomorph : Quotient (c.gluingSetoid (F := F)) ≃ₜ c.TotalSpace (F := F) :=
  c.isQuotientMap_gluingMap.homeomorph

theorem quotientHomeomorph_mk (a : c.ChartSpace (F := F)) :
    c.quotientHomeomorph (Quotient.mk _ a) = c.gluingMap a := rfl

end ANNS.CousinData.Cocycle
