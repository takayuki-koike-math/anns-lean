module

public import ANNS.ChapterIII.PointVanishing

/-! # ANNS III.2.18. Comparison with the maximal ideal including its scalar action. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

variable {U V W : Opens X} {S : Set X}

open Coherence

def idealStalkEquiv (A : Atlas X) (S : Set X) (x : X) :
    fiber (A.vanish S) x ≃+ ↥(A.idealStalk S x) := by
  let f : fiber (A.vanish S) x →+ ↥(A.idealStalk S x) := {
    toFun := fun w ↦ ⟨(forgetStalk A.object x).symm (A.idealInclusion S x w),
      w,((forgetStalk A.object x).apply_symm_apply _).symm⟩
    map_zero' := Subtype.ext (by simp)
    map_add' _ _ := Subtype.ext (by simp) }
  refine AddEquiv.ofBijective f ⟨fun u v e ↦ A.idealInclusion_injective S x
    ((forgetStalk A.object x).symm.injective (congrArg Subtype.val e)),?_⟩
  rintro ⟨z,w,hw⟩
  exact ⟨w,Subtype.ext ((forgetStalk A.object x).symm_apply_eq.mpr hw)⟩

theorem idealStalkEquiv_smul (A : Atlas X) (S : Set X) (x : X)
    (a : LocalRing A.object x) (w : fiber (A.vanish S) x) :
    A.idealStalkEquiv S x (forgetStalk A.object x a • w) = a • A.idealStalkEquiv S x w := by
  let e : LocalRing A.object x ≃+* ringAt A.scalarSheaf x := forgetStalk A.object x
  apply Subtype.ext
  change e.symm (A.idealInclusion S x (e a • w)) = a * e.symm (A.idealInclusion S x w)
  rw [map_smul,smul_eq_mul,map_mul,RingEquiv.symm_apply_apply]

def maximalIdealEquiv (A : Atlas X) (x : X) :
    fiber (A.vanish {x}) x ≃+ ↥(IsLocalRing.maximalIdeal (LocalRing A.object x)) :=
  (A.idealStalkEquiv {x} x).trans (LinearEquiv.ofEq _ _ (A.pointIdeal_stalk x)).toAddEquiv

theorem maximalIdealEquiv_germ (hx : x ∈ U) (s : Sec (A.vanish {x}) U) :
    (A.maximalIdealEquiv x (germ (A.vanish {x}) hx s)).val =
      A.object.space.presheaf.germ U x hx s.val := by
  change (forgetStalk A.object x).symm (A.idealInclusion {x} x _) = _
  rw [RingEquiv.symm_apply_eq,idealInclusion_germ,forgetStalk_germ]
  rfl


end Atlas

end ANNS.ChapterIII.ComplexGeometry
