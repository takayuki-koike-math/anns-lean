module

public import ANNS.ChapterIII.PointTensorQuotient
public import ANNS.ChapterIII.CurvePointClass
public import ANNS.ChapterIII.CurveFiniteSections
public import ANNS.ChapterIII.LineSectionClass

/-! # ANNS III.2, (197). Twisting an arbitrary line by a single negative point subtracts one from its index -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Descent.Frame (sec resR resM)
open DefiningIdeal KodairaEmbedding
variable {M : Mod R} {U V W : Opens R.space} (x : R.space)

namespace Fiber

theorem quotient_size [T1Space R.space] (m : Modules.Invertible M) :
    SkyscraperSize R (sheaf x M) := by
  obtain ⟨c⟩ := Framing.frames_iff.mpr m
  obtain ⟨j,hj⟩ := Section.covers c x
  let e := c.frame j
  apply AtPoint.size (concentrated x M) hj _ (generator_ne x e hj m)
  intro s
  obtain ⟨U,i,hu,t,ht⟩ := local_lift (project x M) s (show x ∈ (⊤ : Opens R.space) from trivial)
  let W := U ⊓ c.family j
  have hw : x ∈ W := ⟨hu,hj⟩
  have k : W ≤ c.family j := inf_le_right
  have l : W ≤ U := inf_le_left
  refine ⟨R.value (U:=W) ⟨x,hw⟩ (Frame.val e k (resM l t)),W,k,hw,?_⟩
  have hr := quotient_generator x e k hw (resM l t)
  have h₁ : resM (M:=M) k (Frame.vec e le_rfl 1) = Frame.vec e k 1 := by
    rw [← Frame.vec_res,map_one]
  unfold pi at hr
  rw [map_res,ht,res_comp] at hr
  unfold pi
  rw [← map_res,h₁]
  exact hr

variable (h : IsComplexManifold R) (b : PureDim R 1) (m : Modules.Invertible M)

include h b m in
theorem kernel_invertible : Modules.Invertible (kernelSheaf x M) :=
  Framing.invertible_tensor (point_invertible h b x) m

theorem kernel_class :
    lineClass (kernelSheaf x M) (kernel_invertible x h b m) =
      lineClass M m - lineOf h (Principal.single (point h b x)) := by
  rw [Framing.remark_3_104_tensor (point_invertible h b x) m,point_class,sub_eq_add_neg,add_comm]

include m in
theorem jump [T1Space R.space] (hk : FinitePair R (kernelSheaf x M)) (hm : FinitePair R M) :
    chi R M = chi R (kernelSheaf x M) + 1 :=
  jumps R (quotient_short (cut x M) (mono x m)) hk hm (quotient_size x m)

end Fiber

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex