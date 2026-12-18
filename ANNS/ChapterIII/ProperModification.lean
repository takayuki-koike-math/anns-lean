module

public import ANNS.ChapterIII.OpenComparison
public import ANNS.ChapterIII.RegularLocus

/-! # ANNS III.2.69. Proper modifications of reduced complex spaces, with the exceptional set specified. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

/-- A restriction of φ to the inverse image of the complement is an open immersion.
The witness may be given in any coordinates. Surjectivity identifies the range. -/
def Away (φ : T ⟶ R) (A : Set R.space) : Prop :=
  ∃ (S : LocRingSpC) (i : S ⟶ T), LocallyRingedSpace.IsOpenImmersion i.val ∧
    range i.val.base = φ.val.base ⁻¹' Aᶜ ∧ LocallyRingedSpace.IsOpenImmersion (i ≫ φ).val

structure Over (φ : T ⟶ R) (A : Set R.space) : Prop where
  source : IsComplexSpace T
  target : IsComplexSpace R
  sourceReduced : Reduced T
  targetReduced : Reduced R
  proper : IsProperMap φ.val.base
  onto : Function.Surjective φ.val.base
  analytic : AnalyticSubset R A
  dense : Dense (φ.val.base ⁻¹' Aᶜ)
  away : Away φ A

def ProperModification (φ : T ⟶ R) := ∃ A, Over φ A

theorem Away.test (h : Away φ A) (j : S ⟶ T) [LocallyRingedSpace.IsOpenImmersion j.val]
    (hj : ∀ x : S.space, φ.val.base (j.val.base x) ∉ A) :
    LocallyRingedSpace.IsOpenImmersion (j ≫ φ).val := by
  obtain ⟨L,i,hi,e,h⟩ := h
  obtain ⟨u,hu,he⟩ := sub_open j i (by rw [e];rintro _ ⟨x,rfl⟩;exact hj x)
  rw [← he,Category.assoc]
  exact comp_open _ _

def outside (ha : AnalyticSubset R A) : Opens R.space :=
  ⟨Aᶜ,(analytic_closed ha).isOpen_compl⟩

abbrev above (φ : T ⟶ R) (ha : AnalyticSubset R A) : Opens T.space :=
  (Opens.map φ.val.base).obj (outside ha)

theorem Over.downstairs (h : Over φ A) : Dense Aᶜ := by
  apply dense_iff_inter_open.mpr
  intro V hv hn
  have he : (φ.val.base ⁻¹' V).Nonempty := hn.preimage h.onto
  obtain ⟨z,hz,ha⟩ := h.dense.inter_open_nonempty _ (hv.preimage φ.val.base.hom.continuous) he
  exact ⟨φ.val.base z,hz,ha⟩

theorem Over.off (h : Over φ A) :
    ∃ e : T.restrict (above φ h.analytic) ≅ R.restrict (outside h.analytic),
      e.hom ≫ inclusion R (outside h.analytic) = inclusion T (above φ h.analytic) ≫ φ := by
  have := h.away.test (inclusion T (above φ h.analytic)) (fun p ↦ p.property)
  apply compare_open
  rw [OpenLift.incl_range]
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact p.property
  intro hx
  obtain ⟨z,rfl⟩ := h.onto x
  exact ⟨⟨z,hx⟩,rfl⟩

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
