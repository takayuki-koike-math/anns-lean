module

public import ANNS.ChapterII.SupportCorrection
public import ANNS.ChapterII.AcyclicNaturality

/-! # ANNS II.3.70. Acyclicity and resolutions for cohomology with supports -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

attribute [local instance] lemma_3_69
variable (S : Supports X) {F : SheafOfModules.{u} R}

theorem proposition_3_70_i (hf : IsFlabby R F) :
    definition_3_48 (gamma R S) F := by
  refine acyclic_of_cokernels _ (IsFlabby R) ?_ hf
  intro T ht h₁ hi
  have h₂ := injective_isFlabby R T.X₂
  exact ⟨supported_surjective R S ht (flabby_off R S _ h₁)
    (sections_surjective_of_flabby_kernel R T ht ⊤),isFlabby_of_shortExact R T ht⟩

section Soft
variable [ParacompactSpace X] [T2Space X]

theorem proposition_3_70_ii (hs : S.Enlarges) (hf : IsSoft R F) :
    definition_3_48 (gamma R S) F := by
  refine acyclic_of_cokernels _ (IsSoft R) ?_ hf
  intro T ht h₁ hi
  have h₂ := flabby_soft R _ (injective_isFlabby R T.X₂)
  exact ⟨supported_surjective R S ht (soft_off R S _ hs h₁)
    (global_surjective_of_soft_kernel R ht h₁),quotient_soft R ht h₁ h₂⟩

theorem proposition_3_70_fine (hs : S.Enlarges) (hf : IsFine R F) :
    definition_3_48 (gamma R S) F :=
  proposition_3_70_ii R S hs (fine_soft R F hf)

theorem compact_soft_acyclic [LocallyCompactSpace X] (hf : IsSoft R F) (q : ℕ) (hq : 0 < q) :
    IsZero ((compactCohomology R q).obj F) :=
  proposition_3_70_ii R _ Supports.compact_enlarges hf q hq

end Soft

def proposition_3_70_iii {K : CochainComplex (SheafOfModules.{u} R) ℕ} {a : F ⟶ K.X 0}
    (h : IsAcyclicResolution (gamma R S) K a) (q : ℕ) :
    (cohomologyWithSupports R S q).obj F ≅
      (((gamma R S).mapHomologicalComplex _).obj K).homology q :=
  proposition_3_49 _ h q

def supports_resolution (I : InjectiveResolution F) (q : ℕ) :
    (cohomologyWithSupports R S q).obj F ≅
      (((gamma R S).mapHomologicalComplex _).obj I.cocomplex).homology q :=
  I.isoRightDerivedObj (gamma R S) q

end SheafModules

end ANNS.ChapterII
