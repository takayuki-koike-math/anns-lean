module

public import ANNS.ChapterII.CechComparisonInduction

/-! # ANNS II.3.80. The Čech and Ext connecting morphisms have the same sign -/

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

variable {T : ShortComplex (AbSheaf X)} (h : T.ShortExact)

/-- A cocycle lifted one cochain at a time computes the derived boundary, even if
the kernel is not acyclic over the members of the cover. -/
theorem boundary_lift (hu : iSup U = ⊤) (c : A T.X₃ U n) (hc : d T.X₃ U n c = 0)
    (b : A T.X₂ U n) (he : cm U T.g n b = c)
    (a : A T.X₁ U (n+1)) (ha : d T.X₁ U (n+1) a = 0)
    (hb : cm U T.f (n+1) a = d T.X₂ U n b) :
    kappa T.X₁ (n+1) hu (cl a ha) = connectingS h n (kappa T.X₃ n hu (cl c hc)) := by
  subst c
  exact kappa_primitive h hu a ha b hb.symm

theorem boundary_compare (hl : Leray T.X₁ U) (n : ℕ) (z : Hc T.X₃ U n) :
    kappa T.X₁ (n+1) hl.1 (connecting h hl n z) =
    Sheaf.H.δ h n (n+1) rfl (kappa T.X₃ n hl.1 z) := by
  obtain ⟨c,hc,rfl⟩ := cl_surj z
  obtain ⟨b,hb⟩ := exists_lift h hl n c
  obtain ⟨a,ha,he,hδ⟩ := remark_3_80 h hl n c hc b hb
  change connecting h hl n (cl c hc) = cl a ha at hδ
  rw [hδ]
  exact boundary_lift h hl.1 c hc b hb a ha he

theorem boundary_on_sections (hu : iSup U = ⊤) (s : S T.X₃.obj ⊤) (b : A T.X₂ U 0)
    (hb : cm U T.g 0 b = augmentation T.X₃ U s) (a : A T.X₁ U 1)
    (ha : d T.X₁ U 1 a = 0) (he : cm U T.f 1 a = d T.X₂ U 0 b) :
    kappa T.X₁ 1 hu (cl a ha) =
      Sheaf.H.δ h 0 1 rfl ((Sheaf.H.equiv₀ T.X₃ (isTerminalTop (α := Opens X))).symm s) := by
  rw [boundary_lift h hu _ (augmentation_closed T.X₃ U s) b hb a ha he,← aug_rep hu,
    kappa_zero]
  have w := Iso.hom_inv_id_assoc (sectionsIso T.X₃ hu) (sheafZero T.X₃).inv
  have ww := ConcreteCategory.congr_hom w s
  rw [ConcreteCategory.comp_apply] at ww
  exact congrArg (connectingS h 0) ww

end Comparison

end OrderedCech

end ANNS.ChapterII
