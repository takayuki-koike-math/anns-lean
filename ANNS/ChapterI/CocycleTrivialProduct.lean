module

public import ANNS.ChapterI.CousinQuotient

/-! # Identity-transition bundles are actual product bundles

The bijection of total spaces is proved continuous and open through the
actual gluing quotient. Its formula in every local chart is (x,v) itself.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Bundle Topology

namespace ANNS.CousinData.Cocycle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (c : Cocycle ι X G)

def rawProductEquiv : c.TotalSpace (F := F) ≃ X × F where
  toFun z := (z.proj,z.snd)
  invFun p := ⟨p.1,p.2⟩
  left_inv z := by cases z; rfl
  right_inv p := by cases p; rfl

variable (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)

include ht

theorem rawProductEquiv_chartLift (i : ι) (p : c.U i × F) :
    c.rawProductEquiv (c.chartLift i p)=(p.1.val,p.2) := by
  change (p.1.val,c.transition ((c.core (F := F)).indexAt p.1) i p.1 • p.2)=_
  rw [ht _ i p.1 ((c.core (F := F)).mem_baseSet_at p.1) p.1.property,one_smul]

theorem rawProductEquiv_continuous : Continuous (c.rawProductEquiv (F := F)) := by
  apply c.isQuotientMap_gluingMap.continuous_iff.mpr
  apply continuous_sigma
  intro i
  change Continuous (fun p : c.U i × F ↦ c.rawProductEquiv (c.chartLift i p))
  simp only [c.rawProductEquiv_chartLift ht]
  exact (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd

theorem rawProductEquiv_isOpenMap : IsOpenMap (c.rawProductEquiv (F := F)) := by
  apply IsOpenMap.of_comp c.gluingMap.continuous c.gluingMap_surjective
  apply isOpenMap_sigma.mpr
  intro i
  change IsOpenMap (fun p : c.U i × F ↦ c.rawProductEquiv (c.chartLift i p))
  simp only [c.rawProductEquiv_chartLift ht]
  exact (c.isOpen_U i).isOpenMap_subtypeVal.prodMap (IsOpenMap.id : IsOpenMap (id : F → F))

def identityTransitionHomeomorph : c.TotalSpace (F := F) ≃ₜ X × F :=
  c.rawProductEquiv.toHomeomorphOfContinuousOpen
    (c.rawProductEquiv_continuous ht) (c.rawProductEquiv_isOpenMap ht)

theorem identityTransitionHomeomorph_projection (z : c.TotalSpace (F := F)) :
    (c.identityTransitionHomeomorph ht z).1=c.projection z := rfl

theorem identityTransitionHomeomorph_chart (i : ι) (x : c.U i) (v : F) :
    c.identityTransitionHomeomorph ht (c.chartLift i (x,v))=(x.val,v) :=
  c.rawProductEquiv_chartLift ht i (x,v)

end ANNS.CousinData.Cocycle
