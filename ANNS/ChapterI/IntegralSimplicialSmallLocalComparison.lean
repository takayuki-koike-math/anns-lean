module

public import ANNS.ChapterI.IntegralSimplicialOpenCoveredComparison
public import ANNS.ChapterI.SubcomplexPreimageIso

/-! # Local comparison F for the actual small subcomplexes

For any simplicial map to ordinary singular simplices, local comparison F
on finite intersections implies comparison F on the corresponding small
subcomplexes. The maps are the actual inclusions and inverse-image maps.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Function
open scoped Simplicial

namespace ANNS.Integral.SimplicialOpen
open ANNS.Integral.SimplicialCochains NativeCechForms

universe u v w
variable (F : Type w) [AddCommGroup F]
variable {M : Type u} [TopologicalSpace M] {X : SSet.{u}}
    (z : X ⟶ SmallSingular.singular M) {κ : Type v} (U : κ → Opens M)

def small : X.Subcomplex := (SmallSingular.cover M (fun i ↦ (U i : Set M))).preimage z

def smallComparison : (small z U : SSet) ⟶ (SmallSingular.cover M (fun i ↦ (U i : Set M)) : SSet) :=
  (SmallSingular.cover M (fun i ↦ (U i : Set M))).fromPreimage z

theorem small_covered : Covered ((small z U).ι ≫ z) U := by
  intro a s
  obtain ⟨i,hi⟩ := (SmallSingular.mem_cover_iff M (fun i ↦ (U i : Set M)) a (z.app a s.val)).mp s.property
  exact ⟨i,(mem_localized_iff _ _ _ _).mpr hi⟩

theorem ordinary_small_covered :
    Covered (SmallSingular.cover M (fun i ↦ (U i : Set M))).ι U := by
  intro a s
  obtain ⟨i,hi⟩ := (SmallSingular.mem_cover_iff M (fun i ↦ (U i : Set M)) a s.val).mp s.property
  exact ⟨i,(mem_localized_iff _ _ _ _).mpr hi⟩

theorem localized_le_small {W : Opens M} (i : κ) (h : W ≤ U i) : localized z W ≤ small z U := by
  intro a s hs
  apply (SmallSingular.mem_cover_iff M (fun i ↦ (U i : Set M)) a (z.app a s)).mpr
  exact ⟨i,fun x ↦ h ((mem_localized_iff z W a s).mp hs x)⟩

def smallLocalIso (W : Opens M) (i : κ) (h : W ≤ U i) :
    (localized ((small z U).ι ≫ z) W : SSet) ≅ (localized z W : SSet) :=
  SimplicialSubcomplex.preimageIso (small z U) (localized z W) (localized_le_small z U i h)

def ordinarySmallLocalIso (W : Opens M) (i : κ) (h : W ≤ U i) :
    (localized (SmallSingular.cover M (fun i ↦ (U i : Set M))).ι W : SSet) ≅
      (SmallSingular.inSubset M (W : Set M) : SSet) :=
  SimplicialSubcomplex.preimageIso _ _
    ((SmallSingular.inSubset_mono M h).trans
      (SmallSingular.inSubset_le_cover M (fun i ↦ (U i : Set M)) i))

theorem small_local_comparison_bijective (W : Opens M) (i : κ) (h : W ≤ U i) (q : ℕ)
    (hloc : Bijective (cohomologyPullback F ((SmallSingular.inSubset M (W : Set M)).fromPreimage z) q)) :
    Bijective (cohomologyPullback F
      (localizedMap ((small z U).ι ≫ z) (SmallSingular.cover M (fun i ↦ (U i : Set M))).ι
        (smallComparison z U) rfl W) q) := by
  apply cohomologyPullback_bijective_of_square F (smallLocalIso z U W i h)
    (ordinarySmallLocalIso U W i h) _ ((SmallSingular.inSubset M (W : Set M)).fromPreimage z) _ q hloc
  ext a : 1
  apply ConcreteCategory.hom_ext
  intro s
  rfl

theorem small_comparison_bijective
    (hloc : ∀ p (t : Fin (p+1) → κ) q,
      Bijective (cohomologyPullback F
        ((SmallSingular.inSubset M (intersection U t : Set M)).fromPreimage z) q)) (q : ℕ) :
    Bijective (cohomologyPullback F (smallComparison z U) q) := by
  apply covered_comparison_bijective F U ((small z U).ι ≫ z)
    (SmallSingular.cover M (fun i ↦ (U i : Set M))).ι (smallComparison z U) rfl
    (small_covered z U) (ordinary_small_covered U) _ q
  intro p t k
  apply small_local_comparison_bijective F z U (intersection U t) (t 0) _ k (hloc p t k)
  intro x hx
  exact (intersection_mem U t x).mp hx 0

end ANNS.Integral.SimplicialOpen
