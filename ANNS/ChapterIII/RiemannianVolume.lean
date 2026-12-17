module

public import ANNS.ChapterIII.ComplexOrientation
public import ANNS.ChapterIII.RealGram

/-! # ANNS III.1.25. The Riemannian volume equals the divided top exterior power -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ExteriorAlgebra ComplexTangent Matrix Positivity
open scoped Matrix ComplexOrder
open scoped TensorProduct

open OneOne

variable {n : ℕ} {A : Mat n}

/-- Riemannian volume in the complex orientation, using the Gram matrix
of the actual metric from III.1.3–4. -/
def riemannianVolume (A : Mat n) : Alg n :=
  ((Real.sqrt (gram A).det : ℝ) : ℂ) • orientedVolume n

theorem riemannianVolume_eq (hA : A.PosDef) :
    riemannianVolume A = A.det • volume n := by
  have hi : A.det.im = 0 := (Complex.pos_iff.mp hA.det_pos).2.symm
  have hr : (A.det.re:ℂ) = A.det := by
    apply Complex.ext <;> simp [hi]
  rw [riemannianVolume,volume_density hA,volume_real,smul_smul,ofReal_mul,
    ofReal_pow, ofReal_ofNat,hr,mul_comm]

theorem remark_1_25_volume (hA : A.PosDef) :
    riemannianVolume A = ((n.factorial:ℂ)⁻¹) • (ppForm singleRow A ^ n) := by
  rw [riemannianVolume_eq hA,omega_power,← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (by exact_mod_cast Nat.factorial_ne_zero n : (n.factorial:ℂ) ≠ 0)]

theorem remark_1_25_on {Ω : Set (H n)} {a : H n → Mat n}
    (ha : ∀ x ∈ Ω, (a x).PosDef) :
    Set.EqOn (fun x ↦ riemannianVolume (a x))
      (fun x ↦ ((n.factorial:ℂ)⁻¹) • (ppForm singleRow (a x) ^ n)) Ω :=
  fun x hx ↦ remark_1_25_volume (ha x hx)

end ANNS.ChapterIII.Bidegree
