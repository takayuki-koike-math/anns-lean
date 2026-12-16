module

public import ANNS.ChapterII.CechComparisonInduction

/-! # ANNS II.3.79(i). Canonical comparisons on each cover and on the direct limit -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {F G L : AbSheaf X} {U : ι → Opens X} {V : κ → Opens X} {n : ℕ}

def comparison (F : AbSheaf X) (n : ℕ) (hu : iSup U = ⊤) :
    group F.obj n U ⟶ AddCommGrpCat.of (Hs F n) :=
  AddCommGrpCat.ofHom (kappa F n hu)

theorem comparison_zero (F : AbSheaf X) (hu : iSup U = ⊤) :
    comparison F 0 hu = (comparisonZero F hu).hom := rfl

theorem comparison_refine (F : AbSheaf X) (n : ℕ) (hu : iSup U = ⊤) (hv : iSup V = ⊤)
    (r : Refinement U V) :
    pullH F.obj n r ≫ comparison F n hv = comparison F n hu := by
  ext z
  exact kappa_refine (F := F) (n := n) r hu hv z

theorem theorem_3_79_i (F : AbSheaf X) (n : ℕ) :
    ∃! k : definition_3_77 F.obj n ⟶ AddCommGrpCat.of (Hs F n),
      ∀ {ι : Type u} (U : ι → Opens X) (h : iSup U = ⊤),
        leg F.obj n h ≫ k = comparison F n h :=
  universal F.obj n (fun _ h ↦ comparison F n h) (comparison_refine F n)

def globalMap (F : AbSheaf X) (n : ℕ) :
    definition_3_77 F.obj n ⟶ AddCommGrpCat.of (Hs F n) :=
  (theorem_3_79_i F n).choose

theorem global_leg (F : AbSheaf X) (n : ℕ) (hu : iSup U = ⊤) :
    leg F.obj n hu ≫ globalMap F n = comparison F n hu :=
  (theorem_3_79_i F n).choose_spec.1 U hu

theorem global_apply (F : AbSheaf X) (n : ℕ) (hu : iSup U = ⊤) (z : Hc F U n) :
    globalMap F n (leg F.obj n hu z) = kappa F n hu z := by
  rw [← ConcreteCategory.comp_apply,global_leg]
  rfl

theorem global_zero (F : AbSheaf X) : globalMap F 0 = globalZero F := by
  apply (theorem_3_79_i F 0).unique
  · exact (theorem_3_79_i F 0).choose_spec.1
  · exact fun _ h ↦ globalZero_leg F h

theorem bijective_zero (F : AbSheaf X) (hu : iSup U = ⊤) :
    Function.Bijective (kappa F 0 hu) := by
  let e := comparisonZero F hu
  exact ⟨(AddCommGrpCat.mono_iff_injective e.hom).mp inferInstance,
    (AddCommGrpCat.epi_iff_surjective e.hom).mp inferInstance⟩

end Comparison

end OrderedCech

end ANNS.ChapterII
