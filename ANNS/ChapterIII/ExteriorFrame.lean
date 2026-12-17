module

public import ANNS.ChapterIII.WeakPositive
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-! # ANNS III.1. The ordered frame in (93) is a subfamily of the exterior basis -/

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

open Set.powersetCard
variable {n p q : ℕ}

/-- Positions of the holomorphic factors followed by the antiholomorphic ones. -/
def joinIndex (J : Index p n) (K : Index q n) : Index (p+q) (n+n) :=
  OrderEmbedding.ofStrictMono
    (Fin.append (fun i ↦ (J i).castAdd n) (fun i ↦ Fin.natAdd n (K i))) (by
    intro i j
    refine Fin.addCases (m := p) (n := q) ?_ ?_ i <;>
      intro a <;> refine Fin.addCases (m := p) (n := q) ?_ ?_ j <;> intro b h <;>
      simp only [Fin.append_left,Fin.append_right]
    · exact J.strictMono (show a < b from h)
    · change (J a).val < n + (K b).val
      omega
    · change p + a.val < b.val at h
      omega
    · exact (Fin.natAdd_lt_natAdd_iff _).mpr (K.strictMono ((Fin.natAdd_lt_natAdd_iff _).mp h)))

@[simp] theorem join_left (J : Index p n) (K : Index q n) (i : Fin p) :
    joinIndex J K (i.castAdd q) = (J i).castAdd n := by
  exact Fin.append_left (fun i ↦ (J i).castAdd n) (fun i ↦ Fin.natAdd n (K i)) i

@[simp] theorem join_right (J : Index p n) (K : Index q n) (i : Fin q) :
    joinIndex J K (Fin.natAdd p i) = Fin.natAdd n (K i) := by
  exact Fin.append_right (fun i ↦ (J i).castAdd n) (fun i ↦ Fin.natAdd n (K i)) i

def code (J : Index p n) (K : Index q n) : Finset (Fin (n+n)) :=
  (ofFinEmbEquiv (joinIndex J K)).val

theorem code_eq {J U : Index p n} {K V : Index q n} :
    code J K = code U V ↔ J = U ∧ K = V := by
  constructor
  · intro h
    have e := ofFinEmbEquiv.injective (show ofFinEmbEquiv (joinIndex J K) =
      ofFinEmbEquiv (joinIndex U V) from Subtype.ext h)
    constructor
    · apply RelEmbedding.ext
      intro i
      simpa using congrArg (fun f : Index (p+q) (n+n) ↦ f (Fin.castAdd q i)) e
    · apply RelEmbedding.ext
      intro i
      simpa using congrArg (fun f : Index (p+q) (n+n) ↦ f (Fin.natAdd p i)) e
  · rintro ⟨rfl,rfl⟩; rfl

def exteriorBasis (n : ℕ) : Module.Basis (Finset (Fin (n+n))) ℂ (Alg n) :=
  (Pi.basisFun ℂ (Fin (n+n))).ExteriorAlgebra

theorem selector_row (J : Index p n) (i : Fin p) :
    (selector J).row i = Pi.basisFun ℂ (Fin n) (J i) := by
  ext j
  simp [selector,Matrix.row,Pi.basisFun_apply,Matrix.one_apply,Pi.single_apply,eq_comm]

def monomial (J : Index p n) (K : Index q n) : Alg n :=
  word .hol (selector J).row * word .anti (selector K).row

theorem monomial_basis (J : Index p n) (K : Index q n) :
    monomial J K = exteriorBasis n (code J K) := by
  rw [monomial,word,word,ιMulti_mul_ιMulti,exteriorBasis,code,basis_apply_powersetCard,
    ιMulti_family,Equiv.symm_apply_apply]
  congr 1
  have hb := ordered_basis n
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;>
    simp only [Function.comp_apply, Fin.append_left,Fin.append_right,selector_row,join_left,join_right]
  · simpa only [Fin.append_left,Fin.append_right,Function.comp_apply] using congrFun hb ((J j).castAdd n)
  · simpa only [Fin.append_left,Fin.append_right,Function.comp_apply] using congrFun hb (Fin.natAdd n (K j))

end ANNS.ChapterIII.Bidegree
