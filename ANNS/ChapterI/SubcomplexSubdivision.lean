module

public import ANNS.ChapterI.SubcomplexChainEmbedding
public import ANNS.ChapterI.SubcomplexQuotientMap
public import ANNS.ChapterI.SubdivisionCycleHomotopy
public import ANNS.ChapterI.SubdivisionFiniteChains
public import Mathlib.Algebra.Homology.Homotopy

/-! # Support-preserving subdivision gives the actual homology inclusion

The data contains an actual endomorphism and actual mathlib chain
homotopy. The theorem derives bijectivity of mathlib's homology map for
the actual simplicial-subcomplex inclusion. The concrete singular construction,
including eventual smallness for every open cover, is proved separately in
`SingularSubdivisionSmall`.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory
open scoped Simplicial

namespace ANNS.SubcomplexSubdivision
open SimplicialCochains SubcomplexChains

universe u
variable {X : SSet.{u}} (A : X.Subcomplex)

structure Data where
  subdivision : integerComplex X ⟶ integerComplex X
  homotopy : Homotopy (𝟙 (integerComplex X)) subdivision
  preserves : ∀ n x,x ∈ chains A n → (subdivision.f n).hom x ∈ chains A n
  homotopy_preserves : ∀ n x,x ∈ chains A n →
    (homotopy.hom n ((ComplexShape.down ℕ).prev n)).hom x ∈ chains A ((ComplexShape.down ℕ).prev n)
  eventually_small : ∀ n x,∃ N,((subdivision.f n).hom^N) x ∈ chains A n

/-- It is enough to prove eventual smallness of each individual simplex. -/
def ofGenerators (s : integerComplex X ⟶ integerComplex X) (H : Homotopy (𝟙 _) s)
    (hs : ∀ n x,x ∈ chains A n → (s.f n).hom x ∈ chains A n)
    (hH : ∀ n x,x ∈ chains A n →
      (H.hom n ((ComplexShape.down ℕ).prev n)).hom x ∈ chains A ((ComplexShape.down ℕ).prev n))
    (hgen : ∀ n (σ : X _⦋n⦌),∃ N,((s.f n).hom^N)
      ((X.ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ)) σ).hom (ULift.up 1)) ∈ chains A n) : Data A where
  subdivision := s
  homotopy := H
  preserves := hs
  homotopy_preserves := hH
  eventually_small n := eventually_small_of_generators X n (chains A n) (s.f n).hom (hs n) (hgen n)

variable (D : Data A)

def correction (n : ℕ) : (integerComplex X).X n →ₗ[ℤ]
    (integerComplex X).X ((ComplexShape.down ℕ).prev n) :=
  (D.homotopy.hom n ((ComplexShape.down ℕ).prev n)).hom

theorem subdivision_closed (n : ℕ) (x : (integerComplex X).X n)
    (hx : ((integerComplex X).sc n).g.hom x=0) :
    ((integerComplex X).sc n).g.hom ((D.subdivision.f n).hom x)=0 := by
  have he := congrArg (fun f : (integerComplex X).X n ⟶
      (integerComplex X).X ((ComplexShape.down ℕ).next n) ↦ f.hom x)
    (D.subdivision.comm n ((ComplexShape.down ℕ).next n))
  change ((integerComplex X).sc n).g.hom ((D.subdivision.f n).hom x)=
    (D.subdivision.f ((ComplexShape.down ℕ).next n)).hom (((integerComplex X).sc n).g.hom x) at he
  rw [he,hx,map_zero]

theorem correction_boundary (n : ℕ) (x : (integerComplex X).X n)
    (hx : ((integerComplex X).sc n).g.hom x=0) :
    ((integerComplex X).sc n).f.hom (correction A D n x)=x-(D.subdivision.f n).hom x := by
  have he := congrArg (fun f : (integerComplex X).X n ⟶ (integerComplex X).X n ↦ f.hom x)
    (D.homotopy.comm n)
  change ((integerComplex X).d n ((ComplexShape.down ℕ).next n)).hom x=0 at hx
  change x=(D.homotopy.hom ((ComplexShape.down ℕ).next n) n).hom
      (((integerComplex X).d n ((ComplexShape.down ℕ).next n)).hom x)+
    ((integerComplex X).d ((ComplexShape.down ℕ).prev n) n).hom
      (correction A D n x)+(D.subdivision.f n).hom x at he
  rw [hx,map_zero,zero_add] at he
  exact (eq_sub_iff_add_eq).mpr he.symm

theorem subdivision_boundary (n : ℕ)
    (y : (integerComplex X).X ((ComplexShape.down ℕ).prev n)) :
    ((integerComplex X).sc n).f.hom ((D.subdivision.f ((ComplexShape.down ℕ).prev n)).hom y)=
      (D.subdivision.f n).hom (((integerComplex X).sc n).f.hom y) :=
  congrArg (fun f : (integerComplex X).X ((ComplexShape.down ℕ).prev n) ⟶
      (integerComplex X).X n ↦ f.hom y)
    (D.subdivision.comm ((ComplexShape.down ℕ).prev n) n)

include D in
theorem inclusion_homology_bijective (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (inclusion A) n).hom := by
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n).map (inclusion A)
  apply SubcomplexHomology.homologyMap_bijective φ
  · intro x
    obtain ⟨z,hz,hgz,b,hb⟩ := Subdivision.small_cycle_representative
      ((integerComplex X).sc n).f.hom ((integerComplex X).sc n).g.hom
      (chains A n) (correction A D n) (D.subdivision.f n).hom
      (subdivision_closed A D n) (correction_boundary A D n) (D.eventually_small n) x.property
    obtain ⟨y,hy⟩ := hz
    have hgy : ((integerComplex (A : SSet)).sc n).g.hom y=0 := by
      apply inclusion_injective A ((ComplexShape.down ℕ).next n)
      rw [map_zero]
      change ((inclusion A).f ((ComplexShape.down ℕ).next n)).hom
        (((integerComplex (A : SSet)).d n ((ComplexShape.down ℕ).next n)).hom y)=0
      rw [inclusion_boundary,hy]
      exact hgz
    refine ⟨⟨y,hgy⟩,-b,?_⟩
    change ((integerComplex X).sc n).f.hom (-b)=((inclusion A).f n).hom y-
      (show (integerComplex X).X n from x.val)
    rw [map_neg,hb,hy]
    exact neg_sub _ _
  · intro x hb
    have hx : ((integerComplex X).sc n).g.hom (((inclusion A).f n).hom x.val)=0 :=
      (SubcomplexHomology.concreteCycles φ x).property
    obtain ⟨v,hv,hv'⟩ := Subdivision.small_boundary_primitive
      ((integerComplex X).sc n).f.hom ((integerComplex X).sc n).g.hom
      (chains A n) (chains A ((ComplexShape.down ℕ).prev n))
      (correction A D n) (D.subdivision.f n).hom (D.subdivision.f ((ComplexShape.down ℕ).prev n)).hom
      (subdivision_closed A D n) (correction_boundary A D n)
      (D.preserves n) (D.homotopy_preserves n) (subdivision_boundary A D n)
      (D.eventually_small ((ComplexShape.down ℕ).prev n)) hx ⟨x.val,rfl⟩ hb
    obtain ⟨y,hy⟩ := hv
    refine ⟨y,inclusion_injective A n ?_⟩
    change ((inclusion A).f n).hom
      (((integerComplex (A : SSet)).d ((ComplexShape.down ℕ).prev n) n).hom y)=
        ((inclusion A).f n).hom x.val
    rw [inclusion_boundary,hy]
    exact hv'

def homologyEquiv (n : ℕ) : (integerComplex (A : SSet)).homology n ≃ₗ[ℤ]
    (integerComplex X).homology n :=
  LinearEquiv.ofBijective (HomologicalComplex.homologyMap (inclusion A) n).hom
    (inclusion_homology_bijective A D n)

theorem homologyEquiv_apply (n : ℕ) (x : (integerComplex (A : SSet)).homology n) :
    homologyEquiv A D n x=(HomologicalComplex.homologyMap (inclusion A) n).hom x := rfl

end ANNS.SubcomplexSubdivision
