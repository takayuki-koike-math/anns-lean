module

public import ANNS.ChapterI.EllipticGramDiagonal

/-! # Gram matrix of a Hermitian core in an arbitrary linear frame

The scalar convention is Lean's, conjugate linear in the first entry.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}


variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    (g : InnerProductSpace.Core ℂ V) (L : Fiber r →ₗ[ℂ] V)

def hermitianBlock (t : ℝ) : Block r :=
  fun a b ↦ (t : ℂ) * g.inner (L (Pi.basisFun ℂ (Fin r) a)) (L (Pi.basisFun ℂ (Fin r) b))

theorem frame_expansion (v : Fiber r) :
    L v = ∑ a,v a • L (Pi.basisFun ℂ (Fin r) a) := by
  simp_rw [← map_smul]
  rw [← map_sum]
  exact congrArg L ((Pi.basisFun ℂ (Fin r)).sum_repr v).symm

theorem hermitianBlock_pair (t : ℝ) (v w : Fiber r) :
    gramPair (hermitianBlock g L t) v w = (t : ℂ) * g.inner (L v) (L w) := by
  let : InnerProductSpace.Core ℂ V := g
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ V)
  change gramPair _ _ _ = (t : ℂ) * inner ℂ (L v) (L w)
  rw [frame_expansion L w,frame_expansion L v,inner_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [packMatrix_apply,hermitianBlock,map_sum,map_mul,Complex.conj_ofReal,
    g.conj_inner_symm,sum_inner,inner_smul_right,inner_smul_left,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem hermitianBlock_positive (hL : Injective L) {t : ℝ} (ht : 0 < t) :
    PositiveBlock (hermitianBlock g L t) := by
  intro v hv
  rw [hermitianBlock_pair,Complex.re_ofReal_mul]
  let : InnerProductSpace.Core ℂ V := g
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ V)
  exact mul_pos ht ((re_inner_self_pos (𝕜 := ℂ)).mpr ((map_ne_zero_iff L hL).mpr hv))

end ANNS.EllipticLocal
