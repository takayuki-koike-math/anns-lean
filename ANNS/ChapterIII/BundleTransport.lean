module

public import ANNS.ChapterIII.CoordinateBundle
public import ANNS.ChapterIII.HolomorphicNative
public import ANNS.ChapterIII.BundleSheafIso

/-! # ANNS III.2.12–14. Transport to prescribed fibers by a family of linear equivalences. -/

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

include P in
theorem finiteDimensional (x : X) : FiniteDimensional ℂ (V x) := by
  obtain ⟨i,hi⟩ := P.cover x
  exact (P.frameEquiv i x hi).symm.finiteDimensional

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    (e : ∀ x, W x ≃ₗ[ℂ] V x)

def transport : Coordinates A W r where
  I := P.I
  U := P.U
  cover := P.cover
  read i x := (P.read i x).comp (e x).toLinearMap
  write i x := (e x).symm.toLinearMap.comp (P.write i x)
  left i x h w := by
    change (e x).symm (P.write i x (P.read i x (e x w))) = _
    rw [P.write_read h,LinearEquiv.symm_apply_apply]
  right i x h v := by
    change P.read i x (e x ((e x).symm (P.write i x v))) = _
    rw [LinearEquiv.apply_symm_apply,P.read_write h]
  good i j x hi hj v := by
    apply ((P.changeL_good hi hj).clm_apply (good_const v)).congr
    filter_upwards [(P.U i).isOpen.eventually_mem hi,(P.U j).isOpen.eventually_mem hj] with z h k
    change P.changeL i j z v = P.read j z (e z ((e z).symm (P.write i z v)))
    rw [P.changeL_apply h k,LinearEquiv.apply_symm_apply]

theorem transport_good {f : ∀ x, W x} :
    (P.transport e).object.data.Good f x ↔ P.Good (fun z ↦ e z (f z)) x := by
  obtain ⟨i,hi⟩ := P.cover x
  exact ((P.transport e).good_iff (i := i) hi).trans (P.good_iff hi).symm

def transportIso : (P.transport e).object.data.Iso P := by
  refine ⟨e,?_⟩
  apply ((P.transport e).object.data.map_iff P).mpr
  apply compatible_of_good
  intro f x h
  exact (P.transport_good e).mp h

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
