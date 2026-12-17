module

public import ANNS.ChapterIII.HolomorphicFrame

/-! # ANNS III.2.11. The coefficient matrix of a frame and its holomorphic inverse -/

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

namespace Frame

variable {P} {T : Opens X} (e : P.Frame T)

variable {i : P.I}

def fromFrame (i : P.I) (x : X) : H r →L[ℂ] H r :=
  ((P.read i x).comp (e.write x)).toContinuousLinearMap

def toFrame (i : P.I) (x : X) : H r →L[ℂ] H r :=
  ((e.read x).comp (P.write i x)).toContinuousLinearMap

def matrixEquiv (hx : x ∈ T) (hi : x ∈ P.U i) : H r ≃L[ℂ] H r :=
  (LinearEquiv.ofLinearMap ((P.read i x).comp (e.write x)) ((e.read x).comp (P.write i x))
    (LinearMap.ext fun w ↦ by simp only [LinearMap.comp_apply,e.write_read hx,P.read_write hi,
      LinearMap.id_apply])
    (LinearMap.ext fun w ↦ by simp only [LinearMap.comp_apply,P.write_read hi,e.read_write hx,
      LinearMap.id_apply])).toContinuousLinearEquiv

theorem inverse_matrix (hx : x ∈ T) (hi : x ∈ P.U i) :
    (e.fromFrame i x).inverse = e.toFrame i x :=
  ContinuousLinearMap.inverse_equiv (e.matrixEquiv hx hi)

theorem from_good (hx : x ∈ T) (hi : x ∈ P.U i) : A.Good (e.fromFrame i) x :=
  good_columns.mpr fun j ↦ (P.good_iff hi).mp (e.column_good hx j)

theorem to_good (hx : x ∈ T) (hi : x ∈ P.U i) : A.Good (e.toFrame i) x := by
  have hin : AnalyticAt ℂ ContinuousLinearMap.inverse (e.fromFrame i x) :=
    (contDiffAt_map_inverse (n := ω) (e.matrixEquiv hx hi)).analyticAt
  apply ((e.from_good hx hi).postcomp hin).congr
  filter_upwards [T.isOpen.eventually_mem hx,(P.U i).isOpen.eventually_mem hi] with y hy hy'
  exact e.inverse_matrix hy hy'

theorem good_iff {f : ∀ y, V y} (hx : x ∈ T) :
    P.Good f x ↔ A.Good (fun z ↦ e.read z (f z)) x := by
  obtain ⟨i,hi⟩ := P.cover x
  rw [P.good_iff (i := i) hi]
  constructor
  · intro h
    apply ((e.to_good hx (i := i) hi).clm_apply h).congr
    filter_upwards [(P.e i).open_baseSet.eventually_mem hi] with y hy
    exact congrArg (e.read y) (P.write_read (i := i) hy _)
  · intro h
    apply ((e.from_good hx (i := i) hi).clm_apply h).congr
    filter_upwards [T.isOpen.eventually_mem hx] with y hy
    exact congrArg (P.read i y) (e.write_read hy _)

end Frame

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
