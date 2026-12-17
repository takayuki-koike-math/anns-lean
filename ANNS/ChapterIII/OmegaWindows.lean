module

public import ANNS.ChapterIII.OmegaColumns

/-! # ANNS III.2.17. Bijectivity on pure holomorphic columns and the local analytic test. -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector TensorProduct

namespace Tangent

open HolBundle.Presentation Bidegree Bidegree.WithFrame
variable {A : Atlas X} (h : A.Pure n) {x : X} {p r : ℕ}

variable (p : ℕ) (E : Object A r) {U : Opens X} {z : X} {i : E.data.I}

theorem omegaRead_injective (hx : x ∈ (omegaWindow h E z i U).base) :
    Function.Injective (omegaRead h p E (omegaWindow h E z i U) x) := by
  intro u v he
  let a := omegaWindow h E z i U
  have hf : (fun j ↦ a.extract x j u) = (fun j ↦ a.extract x j v) := by
    funext j
    have hk := congrFun he j
    rw [omegaRead_window h p E hx,omegaRead_window h p E hx] at hk
    exact (Function.LeftInverse.injective ((forms h p).data.write_read (i := z) hx.1.1))
      (coordinates_injective n p hk)
  exact (a.combine_extract hx u).symm.trans
    ((congrArg (a.combine x) hf).trans (a.combine_extract hx v))

theorem omegaRead_surjective (hx : x ∈ (omegaWindow h E z i U).base)
    (f : Fin r → Bidegree.Alg n) (hf : ∀ j, ofType p 0 (f j)) :
    ∃ w, omegaRead h p E (omegaWindow h E z i U) x w = f := by
  let a := omegaWindow h E z i U
  have hw (j : Fin r) : ∃ u : H (n.choose p), fromCoordinates n p u = f j :=
    coordinate_iff.mpr (hf j)
  choose u hu using hw
  refine ⟨a.combine x (fun j ↦ (forms h p).data.write z x (u j)),?_⟩
  funext j
  rw [omegaRead_window h p E hx,a.extract_combine hx,
    (forms h p).data.read_write (i := z) hx.1.1,hu]

theorem omegaRead_good (hx : x ∈ (omegaWindow h E z i U).base) (u : ∀ y, (valued h p E).V y) :
    (valued h p E).data.Good u x ↔
      ∀ j, ∀ d : Bidegree.Alg n →ₗ[ℂ] ℂ,
        A.Good (fun y ↦ d (omegaRead h p E (omegaWindow h E z i U) y (u y) j)) x := by
  let a := omegaWindow h E z i U
  refine (a.extract_good (forms h p).data (j := z) hx hx.1.1 u).trans ?_
  refine forall_congr' fun j ↦ (good_coordinates p n _).trans ?_
  refine forall_congr' fun d ↦ ?_
  have he := (a.base.isOpen.eventually_mem hx).mono fun y hy ↦ congrArg d
    (omegaRead_window h p E (z := z) (i := i) (U := U) hy (u y) j)
  exact ⟨fun h ↦ h.congr (Filter.EventuallyEq.symm he),fun h ↦ h.congr he⟩

end Tangent


end ANNS.ChapterIII.ComplexGeometry
