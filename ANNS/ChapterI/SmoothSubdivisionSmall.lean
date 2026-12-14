module

public import ANNS.ChapterI.SmoothSubdivisionHomotopy
public import ANNS.ChapterI.SubcomplexChainPreimage
public import ANNS.ChapterI.SingularSubdivisionSmall
public import ANNS.ChapterI.SimplicialUniversalCoefficients

/-! # Smooth small-chain comparison for every actual open cover

Smallness is the inverse image of the ordinary small subcomplex. The
ordinary support estimates and eventual-smallness theorem transfer through
the proved injective inclusion and the literal restricted operators.
No smooth subdivision or excision conclusion is supplied as an input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.SmoothSubdivision
open SimplicialCochains SubcomplexChains SmoothSingular

universe u v w z
variable (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {κ : Type w} (U : κ → Set M)

def cover : (simplicial E M).Subcomplex :=
  (SmallSingular.cover M U).preimage (subcomplex E M).ι

theorem subdivision_preserves (n : ℕ) {x : Chains E M n} (hx : x ∈ chains (cover E M U) n) :
    subdivision E M n x ∈ chains (cover E M U) n := by
  apply (inclusion_mem_preimage_iff (subcomplex E M) (SmallSingular.cover M U) n _).mpr
  rw [inclusion_subdivision]
  exact SingularSubdivision.subdivision_preserves M U n
    ((inclusion_mem_preimage_iff (subcomplex E M) (SmallSingular.cover M U) n x).mp hx)

theorem correction_preserves (n : ℕ) {x : Chains E M n} (hx : x ∈ chains (cover E M U) n) :
    correction E M n x ∈ chains (cover E M U) (n+1) := by
  apply (inclusion_mem_preimage_iff (subcomplex E M) (SmallSingular.cover M U) (n+1) _).mpr
  rw [inclusion_correction]
  exact SingularSubdivision.correction_preserves M U n
    ((inclusion_mem_preimage_iff (subcomplex E M) (SmallSingular.cover M U) n x).mp hx)

theorem inclusion_subdivision_pow (n N : ℕ) (x : Chains E M n) :
    ((inclusion (subcomplex E M)).f n).hom (((subdivision E M n)^N) x)=
      ((SingularSubdivision.subdivision M n)^N) (((inclusion (subcomplex E M)).f n).hom x) := by
  induction N with
  | zero => simp only [pow_zero,one_apply_eq_self]
  | succ N ih =>
    rw [pow_succ' (subdivision E M n) N,pow_succ' (SingularSubdivision.subdivision M n) N]
    simp only [mul_apply_eq_comp]
    rw [inclusion_subdivision,ih]

variable (hU : ∀ i,IsOpen (U i)) (hcover : ∀ x,∃ i,x ∈ U i)

include hU hcover in
theorem eventually_small (n : ℕ) (x : Chains E M n) :
    ∃ N,((subdivision E M n)^N) x ∈ chains (cover E M U) n := by
  obtain ⟨N,hN⟩ := SingularSubdivision.eventually_small M U hU hcover n
    (((inclusion (subcomplex E M)).f n).hom x)
  refine ⟨N,(inclusion_mem_preimage_iff (subcomplex E M) (SmallSingular.cover M U) n _).mpr ?_⟩
  rwa [inclusion_subdivision_pow]

def data : SubcomplexSubdivision.Data (cover E M U) where
  subdivision := subdivisionMap E M
  homotopy := subdivisionHomotopy E M
  preserves n x hx := subdivision_preserves E M U n hx
  homotopy_preserves n x hx := by
    rw [ChainComplex.prev ℕ n,subdivisionHomotopy_component]
    exact correction_preserves E M U n hx
  eventually_small n x := eventually_small E M U hU hcover n x

include hU hcover in
theorem inclusion_homology_bijective (n : ℕ) :
    Function.Bijective (SSet.homologyMap (cover E M U).ι (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom :=
  SubcomplexSubdivision.inclusion_homology_bijective (cover E M U) (data E M U hU hcover) n

include hU hcover in
theorem restriction_bijective (F : Type z) [AddCommGroup F] [Module ℂ F] (n : ℕ) :
    Function.Bijective (cohomologyPullback F (cover E M U).ι n) :=
  cohomologyPullback_bijective_of_homology F _ n (inclusion_homology_bijective E M U hU hcover n)

def restrictionEquiv (F : Type z) [AddCommGroup F] [Module ℂ F] (n : ℕ) :
    Cohomology (simplicial E M) F n ≃ₗ[ℂ] Cohomology (cover E M U : SSet) F n :=
  LinearEquiv.ofBijective (cohomologyPullback F (cover E M U).ι n)
    (restriction_bijective E M U hU hcover F n)

end ANNS.SmoothSubdivision
