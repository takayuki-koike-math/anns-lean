module

public import ANNSUedaBridge.FormalClosedPowers
public import ANNSUedaBridge.FormalClosedTwice
public import ANNSUedaBridge.FormalClosedCofinal

/-! # ANNS IV.2.17. The kernel of the natural restriction to the inherited thickening -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

abbrev equations (J : DefiningIdeal R) (n : ℕ) := thick (inherited J) n

abbrev finiteModule (J : DefiningIdeal R) (n : ℕ) :=
  direct ((equations J n).inclusionMap ≫ J.inclusionMap)

abbrev toLevel (J : DefiningIdeal R) (n : ℕ) : closedModule J ⟶ finiteModule J n :=
  again J.inclusionMap (equations J n).inclusionMap

instance level_epi (J : DefiningIdeal R) (n : ℕ) : Epi (toLevel J n) :=
  again_epi _ _ J.presentation (equations J n).presentation

theorem level_zero (J : DefiningIdeal R) (n : ℕ) (p : J.base) (z : LocalRing R p.val) :
    atMap (toLevel J n) p.val (readStalk J.inclusionMap p.val z) = 0 ↔
      J.germRestrict p z ∈ (equations J n).atPoint p := by
  let K := equations J n
  let r : K.base := ⟨p,(full_thick J n).ge (mem_univ _)⟩
  have pres := comp_closed _ _ J.presentation K.presentation
  rw [toLevel,again_read]
  refine (read_at pres r z).trans ?_
  have e : (K.inclusionMap ≫ J.inclusionMap).val.stalkMap r z =
      K.germRestrict r (J.germRestrict p z) :=
    ConcreteCategory.congr_hom (LocRingSpC.comp_stalk K.inclusionMap J.inclusionMap r) z
  rw [e]
  exact (RingHom.mem_ker.symm.trans
    (SetLike.ext_iff.mp (K.germRestrict_ker r) (J.germRestrict p z)))

theorem level_kernel (J : DefiningIdeal R) (n : ℕ) (x : R.space) (z : At (closedModule J) x) :
    atMap (toLevel J n) x z = 0 ↔ z ∈ Powers.condition (Intrinsic.ideal R) (closedModule J) n x := by
  obtain ⟨a,rfl⟩ := read_onto J.presentation x z
  by_cases hx : x ∈ J.support
  · let p : J.base := ⟨x,hx⟩
    exact (level_zero J n p a).trans ((germ_power J (Intrinsic.ideal R) n p a).trans
      (read_power J (Intrinsic.ideal R) n x a).symm)
  have h : readStalk J.inclusionMap x a = 0 :=
    (read_ideal J x a).mpr (by rw [J.off_support hx];exact Submodule.mem_top)
  rw [h,map_zero]
  exact iff_of_true rfl (Submodule.zero_mem _)

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
