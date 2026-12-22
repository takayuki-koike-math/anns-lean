module

public import ANNS.ChapterIII.BundleStarPairing

/-! # ANNS III.2.(182). The coordinate generator of the canonical line and the complex orientation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open Matrix

open WithFrame.Connection Positivity

set_option backward.defeqAttrib.useBackward true

theorem full_unique (J : Index n n) : J = fullIndex n := by
  have he (K : Index n n) : (ofFinEmbEquiv K).val = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fin]
    exact (ofFinEmbEquiv K).property
  exact ofFinEmbEquiv.injective (Subtype.ext ((he J).trans (he _).symm))

def dzStar (n : ℕ) : Alg n := word .hol (Pi.basisFun ℂ (Fin n))

theorem canonical_blade (J : Index n n) (K : Index 0 n) :
    blade (code J K) = dzStar n := by
  have he : (selector (fullIndex n)).row = Pi.basisFun ℂ (Fin n) :=
    funext fun i ↦ selector_row (fullIndex n) i
  change exteriorBasis n (code J K) = _
  rw [← monomial_basis,monomial,full_unique J,he,word_zero,mul_one]
  rfl

theorem canonical_type (n : ℕ) : ofType n 0 (dzStar n) := by
  rw [← canonical_blade (fullIndex n) (emptyIndex n)]
  exact degree_blade _ _

theorem canonical_norm (n : ℕ) : gram (dzStar n) (dzStar n) = 1 := by
  rw [← canonical_blade (fullIndex n) (emptyIndex n),gram_basis,ite_eq_left rfl]

theorem canonical_pair (n : ℕ) :
    Complex.I ^ (n*n) • (dzStar n * barAlg n (dzStar n)) = volume n := by
  rw [dzStar,bar_hol]
  rfl

theorem top_scalar (hv : ofType n 0 v) : ∃ a : ℂ,v = a • dzStar n := by
  refine type_induction (fun x ↦ ∃ a : ℂ,x = a • dzStar n) (fun J K ↦
    ⟨1,by rw [canonical_blade,one_smul]⟩) ⟨0,(zero_smul _ _).symm⟩ ?_ ?_ hv
  · rintro _ _ ⟨c,rfl⟩ ⟨d,rfl⟩
    exact ⟨c+d,(add_smul c d _).symm⟩
  · rintro c _ ⟨d,rfl⟩
    exact ⟨c*d,smul_smul _ _ _⟩

end ANNS.ChapterIII.Bidegree.FiberHodge
