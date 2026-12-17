module

public import ANNS.ChapterIII.ConjugateFibers

/-! # ANNS III.2.18. Real-smooth bundles from a holomorphic frame and its conjugate. -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

open scoped TensorProduct ComplexConjugate

namespace SmoothCoordinates

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    {h : A.Pure n} (C : SmoothCoordinates h V r) (D : SmoothCoordinates h W s)

def ofHol (h : A.Pure n) [TopologicalSpace (TotalSpace (H r) V)] (P : Presentation A V r) :
    SmoothCoordinates h V r where
  I := P.I
  U := P.U
  cover := P.cover
  read := P.read
  write := P.write
  left _ _ hx := P.write_read hx
  right _ _ hx := P.read_write hx
  smooth i j x hi hj v := by
    apply h.good_smooth
    apply ((P.changeL_good hi hj).clm_apply (good_const v)).congr
    filter_upwards [(P.U i).isOpen.eventually_mem hi,(P.U j).isOpen.eventually_mem hj] with y hy hy'
    exact P.changeL_apply hy hy' v

def conjugate : SmoothCoordinates h (fun x ↦ Bar (V x)) r where
  I := C.I
  U := C.U
  cover := C.cover
  read i x := Bar.read (C.read i x)
  write i x := Bar.write (C.write i x)
  left i x hx v := by
    change Bar.star (C.write i x (conj (conj (C.read i x (Bar.unstar v))))) = v
    rw [starRingEnd_self_apply,C.left i x hx]
    rfl
  right i x hx v := by rw [Bar.read_write,C.right i x hx,starRingEnd_self_apply]
  smooth i j x hi hj v := by
    let := h.charted
    have g := C.smooth i j _ hi hj (conj v)
    exact contMDiffAt_pi_module_iff.mpr fun k ↦
      Complex.conjCLE.toContinuousLinearMap.contMDiff.contMDiffAt.comp x
        (contMDiffAt_pi_module_iff.mp g k)

end SmoothCoordinates

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
