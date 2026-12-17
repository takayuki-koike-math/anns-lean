module

public import ANNS.ChapterIII.BundleHolSections

/-! # ANNS III.2.11–13. Fiberwise linear maps as holomorphic operators in frames -/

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

def IsMap (b : ∀ x, V x →ₗ[ℂ] W x) : Prop :=
  P.total.Regular Q.total (fun z ↦ ⟨z.proj,b z.proj z.snd⟩)

def operator (b : ∀ x, V x →ₗ[ℂ] W x) (i : P.I) (j : Q.I) (x : X) :
    H r →L[ℂ] H s :=
  ((Q.read j x).comp ((b x).comp (P.write i x))).toContinuousLinearMap

theorem operator_apply (i : P.I) (j : Q.I) (v : H r) :
    P.operator Q b i j x v = Q.read j x (b x (P.write i x v)) := rfl

theorem operator_eval {i : P.I} (j : Q.I) {z : TotalSpace (H r) V}
    (hz : z.proj ∈ P.U i) :
    P.operator Q b i j z.proj (P.coeff i z) =
      Q.coeff j ⟨z.proj,b z.proj z.snd⟩ := by
  rw [operator_apply,coeff,P.write_read hz]
  rfl

theorem compatible (h : P.IsMap Q b) : BundleSections.Compatible P.predicate Q.predicate b := by
  apply compatible_of_good
  intro f x hf
  exact (h ⟨x,f x⟩).comp (F := fun z ↦ (⟨z,f z⟩ : TotalSpace (H r) V)) hf

theorem operator_good (h : BundleSections.Compatible P.predicate Q.predicate b)
    {i : P.I} {j : Q.I} (hi : x ∈ P.U i) (hj : x ∈ Q.U j) :
    A.Good (P.operator Q b i j) x := by
  apply good_columns.mpr
  intro k
  let v : H r := Pi.single k 1
  have hw : ∀ y ∈ P.U i, P.predicate.good (fun z ↦ P.write i z v) y :=
    fun _ hy ↦ P.good_write hy (good_const v)
  exact (Q.good_iff hj).mp (BundleSections.Compatible.good h Q.locality _ hw x hi)

theorem of_operators
    (h : ∀ x, ∃ i j, x ∈ P.U i ∧ x ∈ Q.U j ∧ A.Good (P.operator Q b i j) x) :
    P.IsMap Q b := by
  intro z
  obtain ⟨i,j,hi,hj,hm⟩ := h z.proj
  refine (Q.regular_iff (i := j) (f := fun u ↦ ⟨u.proj,b u.proj u.snd⟩) (y := z) hj).mpr
    ⟨P.projection z,?_⟩
  apply ((hm.comp (F := π (H r) V) (P.projection z)).clm_apply (P.coeff_good hi)).congr
  filter_upwards [(P.projection z).1.eventually ((P.U i).isOpen.eventually_mem hi)] with u hu
  exact P.operator_eval Q j (z := u) hu

theorem map_iff : P.IsMap Q b ↔ BundleSections.Compatible P.predicate Q.predicate b := by
  refine ⟨P.compatible Q,fun h ↦ P.of_operators Q ?_⟩
  intro x
  obtain ⟨i,hi⟩ := P.cover x
  obtain ⟨j,hj⟩ := Q.cover x
  exact ⟨i,j,hi,hj,P.operator_good Q h hi hj⟩

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
