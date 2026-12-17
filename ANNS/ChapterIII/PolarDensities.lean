module

public import ANNS.ChapterIII.ConstantWedge

/-! # ANNS III.1.6. Polarization of both the tested matrix and its densities -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000

namespace ANNS.ChapterIII.Bidegree.MeasureCoefficients

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open MeasureTheory Matrix Positivity OneOne
open scoped ComplexOrder ENNReal NNReal Matrix

variable {U : Opens (H n)} {μ ν : Measure (H n)} {f g : H n → ℂ}

def polarVec (j k : Fin n) : Fin 4 → H n :=
  ![e j + (1 : ℂ) • e k, e j + (-1 : ℂ) • e k, e j + I • e k, e j + (-I) • e k]

def polar (w : Fin 4 → ℂ) : ℂ := (4 : ℂ)⁻¹ * (w 0 - w 1 + I * (w 2 - w 3))

theorem polar_value (A : Mat n) (j k : Fin n) :
    polar (fun t ↦ value A (polarVec j k t)) = A j k := by
  let Q (r : ℂ) := value A (e j + r • e k)
  change (4:ℂ)⁻¹ * (Q 1 - Q (-1) + I * (Q I - Q (-I))) = A j k
  simp only [Q,value_eq_h,h_add_left,h_add_right,h_left,h_right,h_e,map_neg,map_one,conj_I]
  ring_nf
  simp only [I_sq]
  ring

theorem value_conjTranspose (A : Mat n) (v : H n) :
    value Aᴴ v = conj (value A v) := by
  simp only [value,conjTranspose_apply,star_def,map_sum,map_mul,starRingEnd_self_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem psd_of_values {A : Mat n} (ha : ∀ v : H n, 0 ≤ value A v) : A.PosSemidef := by
  have hh : A.IsHermitian := by
    ext j k : 2
    rw [← polar_value Aᴴ j k,← polar_value A j k]
    congr 1
    funext t
    rw [value_conjTranspose]
    obtain ⟨r,_,he⟩ := (nonneg_iff_coeff _).mp (ha (polarVec j k t))
    rw [he,Complex.conj_ofReal]
  exact (lines_iff_posSemidef hh).mp fun v ↦ (value_eq_h _ _).symm ▸ ha v

theorem Represents.polarize {S : Fin 4 → Test U → ℂ} {a : Fin 4 → H n → ℂ}
    (hs : ∀ t, Represents U μ (S t) (a t)) :
    Represents U μ (fun φ ↦ polar fun t ↦ S t φ) (fun x ↦ polar fun t ↦ a t x) :=
  (((hs 0).sub (hs 1)).add (((hs 2).sub (hs 3)).smul I)).smul ((4:ℂ)⁻¹)

end ANNS.ChapterIII.Bidegree.MeasureCoefficients
