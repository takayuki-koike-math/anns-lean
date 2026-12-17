module

public import ANNS.ChapterIII.CoordinateBundle
public import ANNS.ChapterIII.HolomorphicNative

/-! # ANNS p.404. Holomorphic direct sums, with fibers the given product spaces. -/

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

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation A W s)
    {b : ∀ x, V x →ₗ[ℂ] W x}

namespace DirectSum

def pack (r s : ℕ) : (H r × H s) ≃L[ℂ] H (r+s) :=
  (LinearEquiv.ofFinrankEq (R := ℂ) (H r × H s) (H (r+s)) (by
    simp [H,Module.finrank_prod])).toContinuousLinearEquiv

theorem coords_good {u : X → H r} {v : X → H s} (hu : A.Good u x) (hv : A.Good v x) :
    A.Good (fun z ↦ pack r s (u z,v z)) x := by
  have h : A.Good (fun z ↦ (u z,v z)) x := AnalyticAt.prod hu hv
  exact h.postcomp ((pack r s).analyticAt _)

def coordinates : Coordinates A (fun x ↦ V x × W x) (r+s) where
  I := P.I × Q.I
  U ij := P.U ij.1 ⊓ Q.U ij.2
  cover x := by
    obtain ⟨i,hi⟩ := P.cover x
    obtain ⟨j,hj⟩ := Q.cover x
    exact ⟨(i,j),hi,hj⟩
  read ij x := (pack r s).toLinearEquiv.toLinearMap.comp
    ((P.read ij.1 x).prodMap (Q.read ij.2 x))
  write ij x := ((P.write ij.1 x).prodMap (Q.write ij.2 x)).comp
    (pack r s).symm.toLinearEquiv.toLinearMap
  left ij x h w := by
    change ((P.write ij.1 x).prodMap (Q.write ij.2 x))
      ((pack r s).symm (pack r s (P.read ij.1 x w.1,Q.read ij.2 x w.2))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact Prod.ext (P.write_read h.1 w.1) (Q.write_read h.2 w.2)
  right ij x h v := by
    apply (pack r s).symm.injective
    let w := (pack r s).symm v
    change (pack r s).symm (pack r s
      (P.read ij.1 x (P.write ij.1 x w.1),Q.read ij.2 x (Q.write ij.2 x w.2))) = w
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact Prod.ext (P.read_write h.1 w.1) (Q.read_write h.2 w.2)
  good ij kl x h k v := by
    let w := (pack r s).symm v
    apply (coords_good ((P.changeL_good h.1 k.1).clm_apply (good_const w.1))
      ((Q.changeL_good h.2 k.2).clm_apply (good_const w.2))).congr
    filter_upwards [(P.U ij.1).isOpen.eventually_mem h.1,(Q.U ij.2).isOpen.eventually_mem h.2,
      (P.U kl.1).isOpen.eventually_mem k.1,(Q.U kl.2).isOpen.eventually_mem k.2] with z a b c d
    rw [P.changeL_apply a c,Q.changeL_apply b d]
    rfl

abbrev bundle : Object A (r+s) := (coordinates P Q).object

end DirectSum

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
