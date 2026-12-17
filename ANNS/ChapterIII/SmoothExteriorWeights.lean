module

public import ANNS.ChapterIII.FieldTable
public import ANNS.ChapterIII.ScalarChain

/-! # ANNS III.1, (125). Smoothness of every coefficient of an arbitrary pulled exterior vector -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {m : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m} {G : H m → H n}

namespace Substitution

theorem block_smooth (h : Substitution F U V) (s : Side) (i : Fin m) (j : Fin n) :
    ContDiffOn ℝ ∞ (fun y ↦ block (hol F y) s i j) U :=
  (h.entry s i j).property.1.congr (fun _ hy ↦ (h.entry_apply hy s i j).symm)

theorem smooth_block_weight {J : H n → Matrix (Fin m) (Fin n) ℂ}
    (h : ∀ s i j, ContDiffOn ℝ ∞ (fun y ↦ block (J y) s i j) U) (v : Alg m) (d : Alg n →ₗ[ℂ] ℂ) :
    ContDiffOn ℝ ∞ (fun y ↦ d (back (J y) v)) U := by
  revert d
  refine basis_induction (fun a ↦ ∀ d : Alg n →ₗ[ℂ] ℂ,
    ContDiffOn ℝ ∞ (fun y ↦ d (back (J y) a)) U) ?_ ?_ ?_ ?_ v
  · intro d
    simp only [map_one]
    exact contDiffOn_const
  · intro a b ha hb d
    simp only [map_add]
    exact (ha d).add (hb d)
  · intro c a ha d
    simp only [map_smul,smul_eq_mul]
    exact contDiffOn_const.mul (ha d)
  · intro s i a ha d
    simp only [map_mul,back_basis,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
    apply ContDiffOn.sum
    intro j _
    exact (h s i j).mul (ha (d.comp (LinearMap.mulLeft ℂ (basisGen s j))))

theorem weight_smooth (h : Substitution F U V) (v : Alg m) (d : Alg n →ₗ[ℂ] ℂ) :
    ContDiffOn ℝ ∞ (fun y ↦ d (back (hol F y) v)) U :=
  smooth_block_weight h.block_smooth v d

variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

def prescribed (h : Substitution F U V) (S : Table (↥V) N) :
    Field N m →ₗ[ℂ] ↥U → Alg n :=
  LinearMap.pi fun y ↦ (back (hol F y)).toLinearMap.comp
    (sample (S.eval ⟨F y,h.map y.property⟩))

theorem substitute (h : Substitution F U V) (T : Table (↥U) M) (S : Table (↥V) N)
    (hs : ∀ (g : H n → ℂ), ContDiffOn ℝ ∞ g U → ∀ a : N, ∃ b : M,
      ∀ y : U, T.eval y b = g y * S.eval ⟨F y,h.map y.property⟩ a) :
    ∃ P : Field N m →ₗ[ℂ] Field M n, ∀ w (y : U),
      T.values n (P w) y = back (hol F y) (S.values m w ⟨F y,h.map y.property⟩) := by
  apply T.realize (h.prescribed S)
  intro a v
  apply T.vector
  intro d
  obtain ⟨b,hb⟩ := hs _ (h.weight_smooth v d) a
  refine ⟨b,fun y ↦ ?_⟩
  change T.eval y b = d (back (hol F y) (S.values m (a ⊗ₜ[ℂ] v) ⟨F y,h.map y.property⟩))
  rw [hb,Table.values_pure,map_smul,map_smul,smul_eq_mul,mul_comm]

end Substitution
end ANNS.ChapterIII.Bidegree
