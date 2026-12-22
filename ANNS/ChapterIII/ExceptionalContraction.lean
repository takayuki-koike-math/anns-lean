module

public import ANNS.ChapterIII.ExceptionalExtension

/-! # ANNS III.2.187. A cofinal finite degree-one condition implies exceptionality -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1470000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Contraction SteinFactorization
variable {f : R ⟶ T} {A B Z : Set R.space} {U V : Opens R.space}
variable (h : IsComplexSpace R)

variable {g : R.restrict U ⟶ T} (d : IsContraction g)
include h d

/-- Glue along the given open set. The hypotheses are insensitive to
    redundant components of U disjoint from the exceptional locus. -/
theorem glue (l : A ⊆ U) (a : exceptional g = (Subtype.val : U → R.space) ⁻¹' A) :
    ∃ (S : LocRingSpC) (f : R ⟶ S), Contracts f A := by
  obtain ⟨S,k,f,t,w⟩ := extend h d
  have same (x y : U) : g.val.base x = g.val.base y → f.val.base x.val = f.val.base y.val :=
    fun i => (w _ _).mpr (.inr ⟨x.property,y.property,i⟩)
  have n (x y : R.space) (e : f.val.base x = f.val.base y) (u : x ≠ y) : x ∈ A := by
    obtain ⟨i,j,b⟩ := ((w _ _).mp e).resolve_left u
    have v := nontrivial h d ⟨x,i⟩ ⟨y,j⟩ b (fun z => u (congrArg Subtype.val z))
    exact (show (⟨x,i⟩ : U) ∈ (Subtype.val : U → R.space) ⁻¹' A from a ▸ v)
  refine ⟨S,f,of_projection h k t ?_ ?_ ?_⟩
  · choose r hr using d.toIsReduction.onto (open_complex h U)
    apply (d.finite.image (fun y => f.val.base (r y).val)).subset
    rintro _ ⟨x,hx,rfl⟩
    let z : U := ⟨x,l hx⟩
    have b : z ∈ exceptional g := a.symm ▸ (show z ∈ Subtype.val ⁻¹' A from hx)
    exact ⟨g.val.base z,b,same (r (g.val.base z)) z (hr _)⟩
  · refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro y ⟨x,hx,b⟩
    by_cases j : y = x
    · exact j.symm ▸ hx
    exact n y x b.symm j
  · intro y hy
    apply Set.Subsingleton.finite
    intro x hx z hz
    by_contra j
    exact hy ⟨x,n x z ((show f.val.base x = y from hx).trans
      (show f.val.base z = y from hz).symm) j,hx⟩

omit h d in
theorem of_basis (m : IsComplexManifold R) (p : Candidate R A) (b : Basis R A) :
    IsExceptional R A := by
  obtain ⟨U,_,l,T,g,t,e⟩ := contract_near m p b ⊤ (subset_univ _)
  exact ⟨m,p,glue (example_2_31_i m) t l e⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional
