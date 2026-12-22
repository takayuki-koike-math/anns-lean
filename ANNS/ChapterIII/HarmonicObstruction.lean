module

public import ANNS.ChapterIII.HarmonicSequenceExact

/-! # ANNS III.2.78. The global splitting obstruction from the cohomology sequence of (170). -/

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

open GermCondition HolBundle.Presentation.RealComparison

abbrev Globals (A : Atlas X) := (pluriharmonic A).functions.sections ⊤

def sectionOf (hf : A.PluriharmonicOn f univ) : Globals A :=
  ⟨fun y ↦ f y,((pluriharmonic A).section_iff (g := f) (fun _ ↦ rfl)).mpr hf⟩

def obstruction (A : Atlas X) : Globals A →+ Hs (GX X ℂ) 1 :=
  sectionBoundary (additive_short A)

theorem split_iff_zero (hf : A.PluriharmonicOn f univ) :
    A.SplitOn f univ ↔ obstruction A (sectionOf hf) = 0 := by
  change _ ↔ sectionBoundary (additive_short A) (sectionOf hf) = 0
  rw [section_kernel]
  constructor
  · rintro ⟨g,k,hg,hk,he⟩
    let t (y : X) := (g y,k y)
    have ht : (pairs A).isSection (U := ⊤) (fun y ↦ t y) :=
      ((pairs A).section_iff (g := t) (fun _ ↦ rfl)).mpr
        fun y hy ↦ ⟨hg y hy,hk y hy⟩
    exact ⟨⟨_,ht⟩,Subtype.ext (funext fun y ↦ (he y.property).symm)⟩
  rintro ⟨s,e⟩
  let t (y : X) := s.val ⟨y,mem_univ y⟩
  have ht := ((pairs A).section_iff (U := ⊤) (f := s.val) (g := t) (fun _ ↦ rfl)).mp s.property
  exact ⟨Prod.fst ∘ t,Prod.snd ∘ t,fun y hy ↦ (ht y hy).1,fun y hy ↦ (ht y hy).2,
    fun y hy ↦ (congrArg (fun z : Globals A ↦ z.val ⟨y,hy⟩) e).symm⟩

theorem split_of_cohomology (hv : ∀ z : Hs (GX X ℂ) 1, z = 0)
    (hf : A.PluriharmonicOn f univ) : A.SplitOn f univ :=
  (split_iff_zero hf).mpr (hv _)

theorem real_of_cohomology (hv : ∀ z : Hs (GX X ℂ) 1, z = 0)
    {u : X → ℝ} (hu : A.PluriharmonicOn (fun x ↦ (u x : ℂ)) univ) : A.AsRealPart u univ :=
  (split_of_cohomology hv hu).real

end HarmonicSequence

end ANNS.ChapterIII.ComplexGeometry
