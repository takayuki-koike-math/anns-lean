module

public import ANNS.ChapterIII.BigradedWords
public import ANNS.ChapterIII.DeterminantTest

/-! # ANNS III.1.5–7. Comparing a top exterior product with the coefficient determinant -/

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

variable {n p q : ℕ}

theorem top_determinant {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : H n [⋀^Fin n]→ₗ[ℂ] V) (M : Matrix (Fin n) (Fin n) ℂ) :
    f M.row = M.det • f (Pi.basisFun ℂ (Fin n)) := by
  let b := Pi.basisFun ℂ (Fin n)
  let L := LinearMap.toSpanSingleton ℂ V (f b)
  have he : f = L.compAlternatingMap b.det := by
    refine b.ext_alternating fun u hu ↦ ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective u (Finite.injective_iff_bijective.mp hu)
    change f (b ∘ σ) = (L.compAlternatingMap b.det) (b ∘ σ)
    rw [AlternatingMap.map_perm,AlternatingMap.map_perm,
      LinearMap.compAlternatingMap_apply,Module.Basis.det_self]
    simp [L]
  have hb : b.toMatrix M.row = Mᵀ := by
    ext i j
    rw [Module.Basis.toMatrix_apply,Pi.basisFun_repr]
    rfl
  conv_lhs => rw [he,LinearMap.compAlternatingMap_apply,Module.Basis.det_apply,hb,det_transpose]
  rfl

theorem word_det (s : Side) (M : Matrix (Fin n) (Fin n) ℂ) :
    word s M.row = M.det • word s (Pi.basisFun ℂ (Fin n)) :=
  top_determinant ((ιMulti ℂ n).compLinearMap (letter s)) M

def pair (u v : Fin p → H n) : Alg n :=
  (I ^ (p*p)) • (word .hol u * word .anti (fun j ↦ conj (v j)))

def volume (n : ℕ) : Alg n :=
  pair (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n))

theorem basis_conj (n : ℕ) :
    (fun j ↦ conj (Pi.basisFun ℂ (Fin n) j)) = Pi.basisFun ℂ (Fin n) := by
  ext i j
  by_cases h : i = j <;> simp [Pi.basisFun_apply,h,Ne.symm]

theorem pair_det (M N : Matrix (Fin n) (Fin n) ℂ) :
    pair M.row N.row = (M.det * conj N.det) • volume n := by
  rw [pair,word_det,volume,pair,basis_conj, RingHom.map_det]
  change I ^ (n*n) • (M.det • word .hol (Pi.basisFun ℂ (Fin n)) *
    word .anti ((starRingEnd ℂ).mapMatrix N).row) = _
  rw [word_det,smul_mul_assoc,mul_smul_comm]
  simp only [smul_smul]
  congr 1
  ring

end ANNS.ChapterIII.Bidegree
