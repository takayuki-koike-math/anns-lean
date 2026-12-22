module

public import Oka.Prelim
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Basic

/-! # III.2.172. Diagonal evaluation of a continuous multilinear form as a homogeneous polynomial -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 970000
set_option synthInstance.maxHeartbeats 220000

open TopologicalSpace
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.Chow

open Set Filter
open scoped Topology
variable {ι : Type} [Fintype ι] {d : ℕ}

open MvPolynomial

abbrev coordinate (j : ι) : ι → ℂ := Pi.single j 1

theorem coordinates_sum (v : ι → ℂ) : ∑ j, v j • coordinate j = v := by
  ext i
  simp [Finset.sum_apply,coordinate,Pi.single_apply]

variable (L : ContinuousMultilinearMap ℂ (fun _ : Fin d ↦ ι → ℂ) ℂ)

/-- Ordered monomials, with the contribution from every permutation. -/
def diagonal : MvPolynomial ι ℂ :=
  ∑ a : Fin d → ι, (∏ k, X (a k)) * C (L fun k ↦ coordinate (a k))

theorem degree : IsHomogeneous (diagonal L) d := by
  apply IsHomogeneous.sum
  intro a _
  have c := IsHomogeneous.prod Finset.univ (fun k ↦ X (a k) : Fin d → MvPolynomial ι ℂ)
    (fun _ ↦ 1) (fun k _ ↦ isHomogeneous_X ℂ (a k))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
    add_zero] using c.mul (isHomogeneous_C ι (L fun k ↦ coordinate (a k)))

theorem diagonal_eval (v : ι → ℂ) : eval v (diagonal L) = L (fun _ ↦ v) := by
  let f := L.toMultilinearMap
  have e := f.map_sum (α := fun _ ↦ ι) (fun _ j ↦ v j • coordinate j)
  simp only [coordinates_sum] at e
  change _ = f (fun _ ↦ v)
  rw [e,diagonal,map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul,map_prod,eval_C,f.map_smul_univ]
  simp only [eval_X,smul_eq_mul]
  rfl

/-- Finite generation selects a finite subset of the given equations. -/
theorem finite_equations (S : Set (MvPolynomial ι ℂ)) :
    ∃ t : Finset (MvPolynomial ι ℂ), (t : Set (MvPolynomial ι ℂ)) ⊆ S ∧
      ∀ v : ι → ℂ, (∀ p ∈ S, eval v p = 0) ↔ ∀ p ∈ t, eval v p = 0 := by
  obtain ⟨t,ht,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial ι ℂ) S).mp (IsNoetherian.noetherian _)
  refine ⟨t,ht,fun v ↦ ⟨fun h p hp ↦ h p (ht hp),?_⟩⟩
  intro h p hp
  have l : Ideal.span (↑t : Set (MvPolynomial ι ℂ)) ≤ RingHom.ker (eval v) :=
    Ideal.span_le.mpr fun _ hx ↦ h _ hx
  rw [Ideal.submodule_span_eq,Ideal.submodule_span_eq] at e
  exact l (e ▸ (Ideal.subset_span hp : p ∈ Ideal.span S))

end ANNS.ChapterIII.ComplexGeometry.Chow
