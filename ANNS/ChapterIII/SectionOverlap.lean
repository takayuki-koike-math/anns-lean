module

public import ANNS.ChapterIII.SectionRelations

/-! # III.2.166. Equality across two presentations is a closed relation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology

open Oka Oka.Grauert Oka.Stein Oka.Transfer Oka.AnalyticSheaf
open Oka.Grauert.AnalyticSpace Oka.Grauert.Cut
open Set Filter
open scoped Topology
variable {X Y Z : AnalyticSpace} {M N : SheafOfModules.{0} X.R}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]
open scoped Oka.Grauert.Cut.Charts

namespace Source

variable (C B : Source X U)

def both (z : (I → C.E) × (J → B.E)) : I ⊕ J → (C.common B).E :=
  Sum.elim (fun i ↦ C.first B (z.1 i)) (fun j ↦ -C.second B (z.2 j))

omit [Fintype I] [Fintype J] in
theorem both_continuous : Continuous (C.both (I := I) (J := J) B) := by
  apply continuous_pi
  rintro (i|j)
  · exact (C.first_continuous B).comp ((continuous_apply i).comp continuous_fst)
  · exact ((C.second_continuous B).comp ((continuous_apply j).comp continuous_snd)).neg

theorem difference (s : I → Sec M U) (t : J → Sec M U)
    (z : (I → C.E) × (J → B.E)) :
    (C.common B).combine (Sum.elim s t) (C.both B z) = C.combine s z.1 - B.combine t z.2 := by
  simp only [combine,both,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    first_coeff,second_coeff,map_neg,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]

/-- This is the closedness needed to glue quotient topologies. Neither map needs to be
    injective, nor must either space of coefficients span all local sections. -/
theorem closed_equal (s : I → Sec M U) (t : J → Sec M U) :
    IsClosed {z : (I → C.E) × (J → B.E) | C.combine s z.1 = B.combine t z.2} := by
  have h := ((C.common B).closed_zero (Sum.elim s t)).preimage
    (C.both_continuous (I := I) (J := J) B)
  simpa only [preimage_ofPred_eq,difference,sub_eq_zero] using h

/-- Compatibility may be tested on any common smaller open, including the empty set. -/
theorem closed_overlap {V : Opens X} (D : Source X V) (k : W ≤ U) (l : W ≤ V)
    (s : I → Sec M U) (t : J → Sec M V) :
    IsClosed {z : (I → C.E) × (J → D.E) |
      rst M k (C.combine s z.1) = rst M l (D.combine t z.2)} := by
  simp only [combine_res]
  exact (C.restrict k).closed_equal (D.restrict l) _ _

end Source

end ANNS.ChapterIII.SectionTopology

