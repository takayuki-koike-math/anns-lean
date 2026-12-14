module

public import ANNS.ChapterI.SimplicialVertexTuples
public import ANNS.ChapterI.SimplicialChainGenerators

/-! # Coning actual chains of vertex tuples

Prepending an apex gives the chain contraction used in affine subdivision.
The degree zero formula retains its augmentation term explicitly.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial BigOperators Classical

namespace ANNS.VertexTuples

open SimplicialChains SimplicialCochains
universe u
variable (V : Type u)

abbrev Chains (n : ℕ) := Chain (simplicial V) n

def boundary (n : ℕ) : Chains V (n+1) →ₗ[ℤ] Chains V n :=
  ((integerComplex (simplicial V)).d (n+1) n).hom

def cone (v : V) (n : ℕ) : Chains V n →ₗ[ℤ] Chains V (n+1) :=
  lift (simplicial V) n (fun s ↦ generator (simplicial V) (Fin.cons v s))

def augmentation : Chains V 0 →ₗ[ℤ] ℤ := lift (simplicial V) 0 (fun _ ↦ 1)

def point (v : V) : Chains V 0 := generator (simplicial V) (fun _ ↦ v)

theorem cone_generator (v : V) (n : ℕ) (s : Fin (n+1) → V) :
    cone V v n (generator (simplicial V) s)=generator (simplicial V) (Fin.cons v s) :=
  lift_generator (simplicial V) n _ s

theorem augmentation_generator (s : Fin 1 → V) :
    augmentation V (generator (simplicial V) s)=1 :=
  lift_generator (simplicial V) 0 _ s

theorem boundary_square (n : ℕ) (x : Chains V (n+2)) :
    boundary V n (boundary V (n+1) x)=0 := by
  exact congrArg (fun f : (integerComplex (simplicial V)).X (n+2) ⟶
      (integerComplex (simplicial V)).X n ↦ f.hom x)
    ((integerComplex (simplicial V)).d_comp_d (n+2) (n+1) n)

theorem boundary_cone_generator (v : V) (n : ℕ) (s : Fin (n+2) → V) :
    boundary V (n+1) (cone V v (n+1) (generator (simplicial V) s))=
      generator (simplicial V) s-cone V v n (boundary V n (generator (simplicial V) s)) := by
  rw [cone_generator]
  change ((integerComplex (simplicial V)).d (n+2) (n+1)).hom
    (generator (simplicial V) (Fin.cons v s))=_
  rw [boundary_generator,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_zsmul,Fin.val_succ,pow_succ,mul_zsmul,
    neg_one_zsmul,zsmul_neg,Finset.sum_neg_distrib,face_apply]
  have hz : Fin.cons v s ∘ (0 : Fin (n+3)).succAbove=s := rfl
  rw [hz,← sub_eq_add_neg]
  change generator (simplicial V) s -
      ∑ j : Fin (n+2),(-1 : ℤ)^j.val • generator (simplicial V) (Fin.cons v s ∘ j.succ.succAbove)=_
  congr 1
  change _=cone V v n (((integerComplex (simplicial V)).d (n+1) n).hom
    (generator (simplicial V) s))
  rw [boundary_generator,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul,cone_generator,face_apply,Fin.cons_comp_succ_succAbove]
  rfl

theorem boundary_cone (v : V) (n : ℕ) (x : Chains V (n+1)) :
    boundary V (n+1) (cone V v (n+1) x)=x-cone V v n (boundary V n x) := by
  have h : (boundary V (n+1)).comp (cone V v (n+1))=
      LinearMap.id-(cone V v n).comp (boundary V n) := by
    apply SimplicialChains.linearMap_ext
    exact boundary_cone_generator V v n
  exact congrArg (fun f : Chains V (n+1) →ₗ[ℤ] Chains V (n+1) ↦ f x) h

theorem boundary_cone_zero (v : V) (x : Chains V 0) :
    boundary V 0 (cone V v 0 x)=x-
      (LinearMap.toSpanSingleton ℤ (Chains V 0) (point V v)) (augmentation V x) := by
  have h : (boundary V 0).comp (cone V v 0)=
      LinearMap.id-(LinearMap.toSpanSingleton ℤ (Chains V 0) (point V v)).comp (augmentation V) := by
    apply SimplicialChains.linearMap_ext
    intro s
    change boundary V 0 (cone V v 0 (generator (simplicial V) s))=
      generator (simplicial V) s-
        (LinearMap.toSpanSingleton ℤ (Chains V 0) (point V v)) (augmentation V (generator (simplicial V) s))
    rw [cone_generator,augmentation_generator,LinearMap.toSpanSingleton_apply,one_smul]
    change ((integerComplex (simplicial V)).d 1 0).hom
      (generator (simplicial V) (Fin.cons v s))=_
    rw [boundary_generator,Fin.sum_univ_two]
    simp only [Fin.val_zero,pow_zero,one_zsmul,Fin.val_one,pow_one,neg_one_zsmul,face_apply]
    rw [← sub_eq_add_neg]
    have hzero : Fin.cons v s ∘ (0 : Fin 2).succAbove=s := rfl
    have hone : Fin.cons v s ∘ (1 : Fin 2).succAbove=(fun _ : Fin 1 ↦ v) := by
      funext i
      fin_cases i
      rfl
    rw [hzero,hone]
    rfl
  exact congrArg (fun f : Chains V 0 →ₗ[ℤ] Chains V 0 ↦ f x) h

theorem augmentation_boundary (x : Chains V 1) : augmentation V (boundary V 0 x)=0 := by
  have h : (augmentation V).comp (boundary V 0)=0 := by
    apply SimplicialChains.linearMap_ext
    intro s
    change augmentation V (((integerComplex (simplicial V)).d 1 0).hom
      (generator (simplicial V) s))=0
    rw [boundary_generator,map_sum]
    simp only [map_zsmul,augmentation_generator]
    change ∑ i : Fin 2,(-1 : ℤ)^i.val • (1 : ℤ)=0
    norm_num [Fin.sum_univ_two]
  exact congrArg (fun f : Chains V 1 →ₗ[ℤ] ℤ ↦ f x) h

end ANNS.VertexTuples
