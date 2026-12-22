module

public import ANNS.ChapterIII.SurfaceGeneratorPath

/-! # ANNS III.2.141. The integral top cohomology of an oriented connected triangulated surface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.SurfaceDegree

open ANNS.CechCochains ANNS.Integral ANNS.Integral.NonnegativeCohomology

variable {X ι : Type} {U : ι → Set X} {i j k l : ι} {x : X}
set_option backward.defeqAttrib.useBackward true

variable [LinearOrder ι]

namespace Orientation
variable (o : Orientation U)

variable [Finite ι]

def synthesize (v : Face U → ℤ) : Z U :=
  ∑ t : Face U, (o.sign t * v t) • o.atFace t

theorem recover (v : Face U → ℤ) : evaluate U (o.synthesize v).val = v := by
  let e := (evaluate U).comp (cycles (δ U) 2).subtype
  change e (∑ t : Face U, (o.sign t * v t) • o.atFace t) = v
  rw [map_sum]
  funext t
  rw [Finset.sum_apply,Finset.sum_eq_single t]
  · rw [map_smul,Pi.smul_apply,smul_eq_mul]
    change _ * evaluate U (o.atFace t).val t = _
    rw [local_entry,mark,ite_eq_left rfl,mul_one,mul_comm (o.sign t),mul_assoc,square,mul_one]
  · intro f _ hn
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    change _ * evaluate U (o.atFace f).val t = _
    rw [local_entry,mark,ite_eq_right (Ne.symm hn),mul_zero,mul_zero]
  simp

theorem project_synthesize (v : Face U → ℤ) (a : Face U) :
    projection U (o.synthesize v) =
      (∑ t : Face U,o.sign t * v t) • projection U (o.atFace a) := by
  rw [synthesize,map_sum,Finset.sum_smul]
  exact Finset.sum_congr rfl fun t _ => by rw [map_smul,o.same t a]

theorem expansion (a : Face U) (v : H₂ U) :
    v = o.pairing v • projection U (o.atFace a) := by
  obtain ⟨w,rfl⟩ := onto U v
  refine Eq.trans ?_ (o.project_synthesize (evaluate U w.val) a)
  apply project_eq _ _ 0
  rw [map_sub,recover,sub_self,map_zero,map_zero]

theorem pairing_injective : Injective o.pairing := by
  obtain ⟨a⟩ := o.nonempty
  intro v w he
  exact (o.expansion a v).trans ((congrArg (· • projection U (o.atFace a)) he).trans
    (o.expansion a w).symm)

def degreeEquiv : H₂ U ≃+ ℤ :=
  AddEquiv.ofBijective o.pairing.toAddMonoidHom ⟨o.pairing_injective,o.pairing_surjective⟩

theorem degree_eval (v : Z U) :
    o.degreeEquiv (projection U v) = ∑ t : Face U,o.sign t * value v.val t.a t.b t.c := rfl

end Orientation

end ANNS.ChapterIII.SurfaceDegree