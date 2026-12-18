module

public import ANNS.ChapterIII.ModuleSectionsExact
public import ANNS.ChapterIII.HarmonicKernel

/-! # ANNS III.2.78. Short exact sequence (170) in sheaves of complex vector spaces and its underlying abelian sequence. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}
namespace HarmonicSequence

open Atlas ANNS.ChapterIII.Pluriharmonic
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped ComplexConjugate
attribute [local instance] OrderedCech.has_ext

variable {A : Atlas X} {U V : Opens X} {x : X} {f g : X → ℂ}

variable (A : Atlas X)

def sequence : ShortComplex (X.Sheaf (ModuleCat.{0} ℂ)) :=
  ShortComplex.mk (inc A) (add A) (by
    ext U c
    exact Subtype.ext (funext fun y ↦ q_ι (c.val y)))

def additive : ShortComplex (AbSheaf X) :=
  ShortComplex.mk (abInc A) (abAdd A) (by
    ext U c
    exact Subtype.ext (funext fun y ↦ q_ι (c.val y)))

theorem additive_short : (additive A).ShortExact := by
  have h := Transition.exact_of_sections (additive A) (by
    intro U s t e
    exact Subtype.ext (ι_injective (s := s.val) (t := t.val) (congrArg Subtype.val e))) (by
    intro U s e
    obtain ⟨t,ht,he⟩ := pair_kernel (A := A) (s := s.val) s.property (congrArg Subtype.val e)
    exact ⟨⟨t,ht⟩,Subtype.ext he⟩)
  refine ShortComplex.ShortExact.mk' h.1 h.2 ?_
  change Epi (abAdd A)
  rw [← TopCat.Sheaf.isLocallySurjective_iff_epi]
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U s x hx
  obtain ⟨V,e,t,ht,he,hv⟩ := q_local (A := A) (s := s.val) s.property hx
  exact ⟨V,e,⟨⟨t,ht⟩,Subtype.ext he⟩,hv⟩

theorem formula_170 : (sequence A).ShortExact := by
  have h := linear_exact_of_sections (sequence A) (by
    intro U s t e
    exact Subtype.ext (ι_injective (s := s.val) (t := t.val) (congrArg Subtype.val e))) (by
    intro U s e
    obtain ⟨t,ht,he⟩ := pair_kernel (A := A) (s := s.val) s.property (congrArg Subtype.val e)
    exact ⟨⟨t,ht⟩,Subtype.ext he⟩)
  refine ShortComplex.ShortExact.mk' h.1 h.2 ?_
  change Epi (add A)
  rw [← TopCat.Sheaf.isLocallySurjective_iff_epi]
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U s x hx
  obtain ⟨V,e,t,ht,he,hv⟩ := q_local (A := A) (s := s.val) s.property hx
  exact ⟨V,e,⟨⟨t,ht⟩,Subtype.ext he⟩,hv⟩

end HarmonicSequence

end ANNS.ChapterIII.ComplexGeometry
