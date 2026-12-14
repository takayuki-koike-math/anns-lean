module

public import ANNS.ChapterI.CousinQuotient
public import Mathlib.Topology.Homeomorph.Quotient

/-! # ANNS I.7.27: refinement leaves the glued bundle unchanged

The homeomorphism is proved through the actual quotient topology: the
refined charts map openly onto the original total space with precisely
the same gluing relation as the restricted Cousin datum.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Bundle Topology

namespace ANNS.CousinData.Cocycle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    (c : Cocycle ι X G)

structure Refinement (κ : Type*) where
  V : κ → Set X
  isOpen_V : ∀ a,IsOpen (V a)
  cover : ∀ x,∃ a,x ∈ V a
  index : κ → ι
  subset : ∀ a,V a ⊆ c.U (index a)

namespace Refinement

variable {c} {κ : Type*} (r : c.Refinement κ)

def cocycle : Cocycle κ X G where
  U := r.V
  isOpen_U := r.isOpen_V
  cover := r.cover
  transition a b := c.transition (r.index a) (r.index b)
  continuousOn_transition a b := (c.continuousOn_transition _ _).mono
    (fun _ h ↦ ⟨r.subset a h.1,r.subset b h.2⟩)
  cocycle a b d x ha hb hd := c.cocycle _ _ _ x (r.subset a ha) (r.subset b hb) (r.subset d hd)

variable [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

def chartHomeomorph (a : κ) : (c.projection (F := F) ⁻¹' r.V a) ≃ₜ r.V a × F :=
  (c.localTrivialization (r.index a)).preimageHomeomorph (r.subset a)

def chartLift (a : κ) (p : r.V a × F) : c.TotalSpace (F := F) :=
  ((r.chartHomeomorph (F := F) a).symm p).1

theorem chartLift_eq (a : κ) (p : r.V a × F) :
    r.chartLift a p = c.chartLift (r.index a) (⟨p.1,r.subset a p.1.2⟩,p.2) := rfl

theorem continuous_chartLift (a : κ) : Continuous (r.chartLift (F := F) a) :=
  continuous_subtypeVal.comp (r.chartHomeomorph a).symm.continuous

theorem isOpenMap_chartLift (a : κ) : IsOpenMap (r.chartLift (F := F) a) :=
  ((r.isOpen_V a).preimage c.continuous_projection).isOpenMap_subtypeVal.comp
    (r.chartHomeomorph a).symm.isOpenMap

def gluingMap : C(r.cocycle.ChartSpace (F := F),c.TotalSpace (F := F)) :=
  ⟨fun p ↦ r.chartLift p.1 p.2,continuous_sigma r.continuous_chartLift⟩

theorem gluingMap_surjective : Function.Surjective (r.gluingMap (F := F)) := by
  intro z
  obtain ⟨a,ha⟩ := r.cover z.proj
  exact ⟨⟨a,r.chartHomeomorph a ⟨z,ha⟩⟩,
    congrArg Subtype.val ((r.chartHomeomorph a).symm_apply_apply ⟨z,ha⟩)⟩

theorem isQuotientMap_gluingMap : IsQuotientMap (r.gluingMap (F := F)) :=
  (isOpenMap_sigma.mpr r.isOpenMap_chartLift).isQuotientMap
    r.gluingMap.continuous r.gluingMap_surjective

theorem gluingMap_eq_iff (a b : r.cocycle.ChartSpace (F := F)) :
    r.gluingMap a = r.gluingMap b ↔ r.cocycle.gluingRelation a b := by
  change c.gluingMap ⟨r.index a.1,(⟨a.2.1,r.subset a.1 a.2.1.2⟩,a.2.2)⟩ =
    c.gluingMap ⟨r.index b.1,(⟨b.2.1,r.subset b.1 b.2.1.2⟩,b.2.2)⟩ ↔ _
  exact c.gluingMap_eq_iff _ _

theorem gluingSetoid_eq : r.cocycle.gluingSetoid (F := F) = Setoid.ker r.gluingMap := by
  ext a b
  exact (r.cocycle.gluingSetoid_rel a b).trans (r.gluingMap_eq_iff a b).symm

/-- I.7.27, as an actual homeomorphism between the two glued total spaces. -/
def totalSpaceHomeomorph : r.cocycle.TotalSpace (F := F) ≃ₜ c.TotalSpace (F := F) :=
  r.cocycle.quotientHomeomorph.symm.trans
    ((Homeomorph.Quotient.congrRight (fun a b ↦ by rw [r.gluingSetoid_eq])).trans
      r.isQuotientMap_gluingMap.homeomorph)

theorem totalSpaceHomeomorph_gluingMap (a : r.cocycle.ChartSpace (F := F)) :
    r.totalSpaceHomeomorph (r.cocycle.gluingMap a) = r.gluingMap a := by
  change r.totalSpaceHomeomorph (r.cocycle.quotientHomeomorph (Quotient.mk _ a)) = _
  simp only [totalSpaceHomeomorph,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  rfl

theorem totalSpaceHomeomorph_projection (z : r.cocycle.TotalSpace (F := F)) :
    c.projection (r.totalSpaceHomeomorph z) = r.cocycle.projection z := by
  obtain ⟨a,rfl⟩ := r.cocycle.gluingMap_surjective z
  rw [r.totalSpaceHomeomorph_gluingMap]
  rfl

/-- In refined local coordinates the homeomorphism is the identity on the fiber;
in particular it preserves the G-structure, with coordinate change 1 in G. -/
theorem totalSpaceHomeomorph_chart (a : κ) (x : r.V a) (v : F) :
    c.localTrivialization (r.index a)
      (r.totalSpaceHomeomorph (r.cocycle.chartLift a (x,v))) = ((x : X),v) := by
  have h := r.totalSpaceHomeomorph_gluingMap (F := F) ⟨a,(x,v)⟩
  change r.totalSpaceHomeomorph (r.cocycle.chartLift a (x,v)) = r.chartLift a (x,v) at h
  rw [h,r.chartLift_eq,c.chartLift_transition _ _ (r.subset a x.2) (r.subset a x.2),
    c.transition_self _ (r.subset a x.2),one_smul]

end Refinement
end ANNS.CousinData.Cocycle
