module

public import ANNS.ChapterI.SubcomplexHomotopyRestriction
public import ANNS.ChapterI.SubcomplexChainPreimage
public import ANNS.ChapterI.SubcomplexSubdivision

/-! # Relative subdivision inside a preserved subcomplex

An ambient subdivision and homotopy restrict to actual chains of a
subcomplex. Eventual smallness is needed only for its simplex generators.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.SubcomplexChains
open SimplicialCochains

universe u
variable {X : SSet.{u}} (A : X.Subcomplex)
    (s : integerComplex X ⟶ integerComplex X)
    (hs : ∀ n x,x ∈ chains A n → (s.f n).hom x ∈ chains A n)
    (H : Homotopy (𝟙 (integerComplex X)) s)
    (hH : ∀ n x,x ∈ chains A n → (H.hom n (n+1)).hom x ∈ chains A (n+1))

include hH in
theorem homotopy_preserves_all (i j : ℕ) (x : (integerComplex X).X i) (hx : x ∈ chains A i) :
    (H.hom i j).hom x ∈ chains A j := by
  by_cases h : (ComplexShape.down ℕ).Rel j i
  · have hj : i+1=j := h
    subst j
    exact hH i x hx
  · rw [H.zero i j h]
    exact Submodule.zero_mem _

def restrictedHomotopy : Homotopy (𝟙 (integerComplex (A : SSet))) (restrictChainMap A A s hs) :=
  (Homotopy.ofEq (restrictChainMap_id A).symm).trans
    (restrictHomotopy A A _ s (fun _ _ hx ↦ hx) hs H (homotopy_preserves_all A s H hH))

theorem inclusion_restrictedHomotopy (i j : ℕ) (x : (integerComplex (A : SSet)).X i) :
    ((inclusion A).f j).hom ((restrictedHomotopy A s hs H hH).hom i j |>.hom x)=
      (H.hom i j).hom (((inclusion A).f i).hom x) := by
  simp only [restrictedHomotopy,Homotopy.trans,Homotopy.ofEq,zero_add]
  exact inclusion_restrictLinear A A i j (H.hom i j).hom (homotopy_preserves_all A s H hH i j) x

theorem inclusion_restrictChainMap_pow (n N : ℕ) (x : (integerComplex (A : SSet)).X n) :
    ((inclusion A).f n).hom ((((restrictChainMap A A s hs).f n).hom^N) x)=
      ((s.f n).hom^N) (((inclusion A).f n).hom x) := by
  induction N with
  | zero => simp only [pow_zero,one_apply_eq_self]
  | succ N ih =>
    rw [pow_succ' ((restrictChainMap A A s hs).f n).hom N,pow_succ' (s.f n).hom N]
    simp only [mul_apply_eq_comp]
    change ((inclusion A).f n).hom
      (restrictLinear A A n n (s.f n).hom (hs n) ((((restrictChainMap A A s hs).f n).hom^N) x))=_
    rw [inclusion_restrictLinear,ih]

variable (B : X.Subcomplex)
    (hsB : ∀ n x,x ∈ chains B n → (s.f n).hom x ∈ chains B n)
    (hHB : ∀ n x,x ∈ chains B n → (H.hom n (n+1)).hom x ∈ chains B (n+1))
    (hgen : ∀ n (σ : (A : SSet) _⦋n⦌),∃ N,((s.f n).hom^N)
      (SimplicialChains.generator X σ.val) ∈ chains B n)

def relativeSubdivisionData : SubcomplexSubdivision.Data (B.preimage A.ι) :=
  SubcomplexSubdivision.ofGenerators (B.preimage A.ι) (restrictChainMap A A s hs)
    (restrictedHomotopy A s hs H hH)
    (by
      intro n x hx
      apply (inclusion_mem_preimage_iff A B n _).mpr
      change ((inclusion A).f n).hom (restrictLinear A A n n (s.f n).hom (hs n) x) ∈ chains B n
      rw [inclusion_restrictLinear]
      exact hsB n _ ((inclusion_mem_preimage_iff A B n x).mp hx))
    (by
      intro n x hx
      apply (inclusion_mem_preimage_iff A B ((ComplexShape.down ℕ).prev n) _).mpr
      rw [inclusion_restrictedHomotopy,ChainComplex.prev ℕ n]
      exact hHB n _ ((inclusion_mem_preimage_iff A B n x).mp hx))
    (by
      intro n σ
      obtain ⟨N,hN⟩ := hgen n σ
      refine ⟨N,(inclusion_mem_preimage_iff A B n _).mpr ?_⟩
      rw [inclusion_restrictChainMap_pow]
      change ((s.f n).hom^N) (SimplicialChains.pushforward A.ι n
        (SimplicialChains.generator (A : SSet) σ)) ∈ chains B n
      rw [SimplicialChains.pushforward_generator]
      exact hN)

end ANNS.SubcomplexChains
