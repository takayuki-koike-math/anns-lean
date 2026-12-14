module

public import ANNS.ChapterI.ExteriorPartialAlternation
public import Mathlib.Tactic.Module

/-! # Bilinear exterior products and their exact antisymmetrization factors

The product uses mathlib's actual shuffle-normalized exterior product, followed
by an arbitrary bilinear pairing. These identities retain all factorials.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Equiv TensorProduct

namespace ANNS.ExteriorProduct

variable {R E F G H : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def raw (B : F →ₗ[R] G →ₗ[R] H) (a : (ι → E) →ₘₗ[R] F) (b : (κ → E) →ₘₗ[R] G) :
    (ι ⊕ κ → E) →ₘₗ[R] H := (TensorProduct.lift B).compMultilinearMap (a.domCoprod b)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem raw_apply (B : F →ₗ[R] G →ₗ[R] H) (a : (ι → E) →ₘₗ[R] F)
    (b : (κ → E) →ₘₗ[R] G) (v : ι ⊕ κ → E) :
    raw B a b v=B (a (v ∘ Sum.inl)) (b (v ∘ Sum.inr)) := rfl

def wedge (B : F →ₗ[R] G →ₗ[R] H) (a : E [⋀^ι]→ₗ[R] F) (b : E [⋀^κ]→ₗ[R] G) :
    E [⋀^ι ⊕ κ]→ₗ[R] H := (TensorProduct.lift B).compAlternatingMap (a.domCoprod b)

theorem alternatization_raw (B : F →ₗ[R] G →ₗ[R] H) (a : (ι → E) →ₘₗ[R] F)
    (b : (κ → E) →ₘₗ[R] G) :
    (raw B a b).alternatization=wedge B a.alternatization b.alternatization := by
  rw [raw,LinearMap.compMultilinearMap_alternatization,MultilinearMap.domCoprod_alternatization]
  rfl

theorem wedge_apply (B : F →ₗ[R] G →ₗ[R] H) (a : E [⋀^ι]→ₗ[R] F)
    (b : E [⋀^κ]→ₗ[R] G) (v : ι ⊕ κ → E) :
    wedge B a b v=∑ σ : Perm.ModSumCongr ι κ,σ.out.sign •
      B (a (fun i ↦ v (σ.out (Sum.inl i)))) (b (fun j ↦ v (σ.out (Sum.inr j)))) := by
  classical
  rw [wedge,LinearMap.compAlternatingMap_apply,AlternatingMap.domCoprod_apply,sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [show AlternatingMap.domCoprod.summand a b σ=
      AlternatingMap.domCoprod.summand a b (Quotient.mk'' σ.out) from
        congrArg _ (Quotient.out_eq σ).symm,AlternatingMap.domCoprod.summand_mk'']
  simp [TensorProduct.lift.tmul]

theorem wedge_add_left (B : F →ₗ[R] G →ₗ[R] H) (a a' : E [⋀^ι]→ₗ[R] F)
    (b : E [⋀^κ]→ₗ[R] G) : wedge B (a+a') b=wedge B a b+wedge B a' b := by
  ext v
  simp [wedge_apply,Finset.sum_add_distrib]

theorem wedge_add_right (B : F →ₗ[R] G →ₗ[R] H) (a : E [⋀^ι]→ₗ[R] F)
    (b b' : E [⋀^κ]→ₗ[R] G) : wedge B a (b+b')=wedge B a b+wedge B a b' := by
  ext v
  simp [wedge_apply,Finset.sum_add_distrib]

theorem wedge_smul_left (B : F →ₗ[R] G →ₗ[R] H) (c : R) (a : E [⋀^ι]→ₗ[R] F)
    (b : E [⋀^κ]→ₗ[R] G) : wedge B (c • a) b=c • wedge B a b := by
  ext v
  simp only [wedge_apply,smul_apply,map_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact smul_comm _ _ _

theorem wedge_smul_right (B : F →ₗ[R] G →ₗ[R] H) (c : R) (a : E [⋀^ι]→ₗ[R] F)
    (b : E [⋀^κ]→ₗ[R] G) : wedge B a (c • b)=c • wedge B a b := by
  ext v
  simp only [wedge_apply,smul_apply,map_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact smul_comm _ _ _

def wedgeLM (B : F →ₗ[R] G →ₗ[R] H) :
    (E [⋀^ι]→ₗ[R] F) →ₗ[R] (E [⋀^κ]→ₗ[R] G) →ₗ[R] E [⋀^ι ⊕ κ]→ₗ[R] H :=
  LinearMap.mk₂ R (wedge B) (wedge_add_left B) (wedge_smul_left B)
    (wedge_add_right B) (wedge_smul_right B)

theorem wedge_nsmul_left (B : F →ₗ[R] G →ₗ[R] H) (c : ℕ) (a : E [⋀^ι]→ₗ[R] F)
    (b : E [⋀^κ]→ₗ[R] G) : wedge B (c • a) b=c • wedge B a b :=
  congrArg (fun L : (E [⋀^κ]→ₗ[R] G) →ₗ[R] E [⋀^ι ⊕ κ]→ₗ[R] H ↦ L b)
    (map_nsmul (wedgeLM B) c a)

theorem wedge_nsmul_right (B : F →ₗ[R] G →ₗ[R] H) (c : ℕ) (a : E [⋀^ι]→ₗ[R] F)
    (b : E [⋀^κ]→ₗ[R] G) : wedge B a (c • b)=c • wedge B a b :=
  map_nsmul (wedgeLM B a) c b

theorem alternatization_raw_alternating (B : F →ₗ[R] G →ₗ[R] H)
    (a : E [⋀^ι]→ₗ[R] F) (b : E [⋀^κ]→ₗ[R] G) :
    (raw B a.toMultilinearMap b.toMultilinearMap).alternatization=
      ((Fintype.card ι).factorial*(Fintype.card κ).factorial) • wedge B a b := by
  rw [raw,LinearMap.compMultilinearMap_alternatization,MultilinearMap.domCoprod_alternatization_eq]
  ext v
  simp [wedge]

end ANNS.ExteriorProduct
