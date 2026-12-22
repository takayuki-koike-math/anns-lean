module

public import ANNS.ChapterIII.PointTensorValue
public import ANNS.ChapterIII.PointFiberSize
public import ANNS.ChapterIII.CurvePrimePoints
public import ANNS.ChapterIII.ScalarGerm

/-! # ANNS III.2, (197). The quotient of a line sheaf by its multiple by the point ideal -/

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

variable (e : Frame M V)

theorem off (hx : x ∉ U) (s : sec M U) : pi x s = 0 := by
  let J := vanishing R {x}
  have a : (1 : Sections R.space U) ∈ J.onOpen U := by
    apply (vanishing_iff _).mpr
    rintro ⟨y,hy⟩ (he : y = x)
    exact (hx (he ▸ hy)).elim
  let f : sec J.asModule U := ⟨(1 : Sections R.space U),a⟩
  have h := quotient_zero (J.multiply M) (RankDescent.pureTensor f s)
  rw [J.multiply_pure,show J.sectionScalar f = 1 from rfl,one_smul] at h
  exact h

theorem concentrated (M : Mod R) : AtPoint (sheaf x M) x := by
  intro U hx s
  apply local_zero
  intro y hy
  obtain ⟨V,i,hv,t,he⟩ := local_lift (project x M) s hy
  exact ⟨V,i,hv,he.symm.trans (off x (fun h => hx (i h)) t)⟩

theorem mono (m : Modules.Invertible M) : Mono (cut x M) :=
  (vanishing R {x}).multiply_mono M (Descent.Twist.invertible_flat m)

theorem generator_ne (hx : x ∈ V) (m : Modules.Invertible M) :
    pi x (Frame.vec e le_rfl 1) ≠ 0 := by
  intro hh
  obtain ⟨t,ht⟩ := quotient_ker (cut x M) (mono x m) _ hh
  have he := value_zero x e le_rfl hx t
  rw [ht,Frame.val_vec,map_one] at he
  exact one_ne_zero he

theorem quotient_generator (k : U ≤ V) (hx : x ∈ U) (s : sec M U) :
    pi x s = constOn R U (R.value (U:=U) ⟨x,hx⟩ (Frame.val e k s)) •
      pi x (Frame.vec e k 1) := by
  let J := vanishing R {x}
  let a := Frame.val e k s
  let p : U := ⟨x,hx⟩
  let c := constOn R U (R.value p a)
  have he : R.value p c = R.value p a := by
    exact (value_res (U:=⊤) (R:=R) le_top _ p).trans (LocalCoordinates.scalar_value _ _ _)
  have hf : a - c ∈ J.onOpen U := by
    apply (vanishing_iff _).mpr
    rintro ⟨y,hy⟩ (hy' : y = x)
    subst y
    rw [map_sub]
    exact sub_eq_zero.mpr he.symm
  let f : sec J.asModule U := ⟨a-c,hf⟩
  let w := Frame.vec e k 1
  have hv : a • w = s := by
    change Frame.val e k s • Frame.vec e k 1 = _
    rw [← map_smul,smul_eq_mul,mul_one,Frame.vec_val]
  have h := quotient_zero (J.multiply M) (RankDescent.pureTensor f w)
  rw [J.multiply_pure,show J.sectionScalar f = a - c from rfl,sub_smul,hv,map_sub,
    map_smul] at h
  exact sub_eq_zero.mp h

end Fiber

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex