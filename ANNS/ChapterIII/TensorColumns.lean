module

public import ANNS.ChapterIII.TensorExtraction

/-! # ANNS III.2.17. Testing holomorphicity in the columns of a tensor. -/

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

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation A W s)

namespace HomBundle

theorem columns {i : P.I} {j : Q.I} (hi : x ∈ P.U i) (hj : x ∈ Q.U j)
    (u : ∀ x, V x →ₗ[ℂ] W x) :
    (bundle P Q).data.Good u x ↔
      ∀ k : Fin r, Q.Good (fun z ↦ u z (P.write i z (Pi.single k 1))) x := by
  have h : (bundle P Q).data.Good u x ↔
      A.Good (fun z ↦ express P Q i j z (u z)) x := by
    refine ((coordinates P Q).good_iff (i := (i,j)) ⟨hi,hj⟩).trans ⟨fun h ↦ ?_,
      fun h ↦ h.postcomp ((pack r s).analyticAt _)⟩
    exact (h.postcomp ((pack r s).symm.analyticAt _)).congr
      (Eventually.of_forall fun y ↦ (pack r s).symm_apply_apply (express P Q i j y (u y)))
  rw [h,good_columns]
  exact forall_congr' fun k ↦ (Q.good_iff hj).symm

end HomBundle

namespace Display

variable {P} (a : P.Display) {j : Q.I}

theorem extract_contract (hj : x ∈ Q.U j) (i : Fin r) (k : Fin s)
    (t : W x ⊗[ℂ] V x) :
    a.frame.read x (Tensor.contract Q x t
      ((Dual.bundle Q).data.write j x (Pi.single k 1))) i =
      Q.read j x (a.extract x i t) k := by
  induction t using TensorProduct.inductionOn with
  | tmul w v =>
    have he := Dual.pairing Q (i := j) hj
      ((Dual.bundle Q).data.write j x (Pi.single k 1)) w
    rw [(Dual.bundle Q).data.read_write (i := j) hj] at he
    simp only [Tensor.pure,extract_pure,← he,map_smul,Pi.smul_apply,smul_eq_mul]
    simp [mul_comm]
  | add _ _ hu hv =>
    simp only [map_add,LinearMap.add_apply,Pi.add_apply,hu,hv]

theorem extract_good (ha : x ∈ a.base) (hj : x ∈ Q.U j) (u : ∀ x, W x ⊗[ℂ] V x) :
    (Tensor.bundle Q P).data.Good u x ↔
      ∀ i : Fin r, A.Good (fun y ↦ Q.read j y (a.extract y i (u y))) x := by
  obtain ⟨l,hl⟩ := P.cover x
  rw [Tensor.good_iff,HomBundle.columns (Dual.bundle Q).data P (i := j) hj hl]
  simp only [a.frame.good_iff (a.valid ha),good_pi]
  rw [forall_comm]
  refine forall_congr' fun i ↦ forall_congr' fun k ↦ ?_
  have he := ((Q.U j).isOpen.eventually_mem hj).mono
    (fun y hy ↦ a.extract_contract Q hy i k (u y))
  exact ⟨fun h ↦ h.congr he,fun h ↦ h.congr (Filter.EventuallyEq.symm he)⟩

end Display

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
