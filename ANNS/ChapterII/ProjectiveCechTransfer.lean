module

public import ANNS.ChapterII.ProjectiveCechIso
public import ANNS.ChapterII.CechLerayComparison

/-! # ANNS II.3.119, Transport to the canonical map on sheaf cohomology -/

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
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace Towers

variable (U : ι → Opens X) (D : ℕᵒᵖ ⥤ AbSheaf X) (q : ℕ) (hu : iSup U = ⊤)

def kappaTower (hu : iSup U = ⊤) : D ⋙ classes U q ⟶ D ⋙ cohom X q where
  app i := comparison (D.obj i) q hu
  naturality i j f := by
    apply ConcreteCategory.hom_ext
    intro z
    exact kappa_natural (D.map f) hu z

abbrev towerCanonical := limit.post D (cohom X q)

theorem compare_square (hu : iSup U = ⊤) :
    comparison (limit D) q hu ≫ towerCanonical D q =
    compare U D q ≫ lim.map (kappaTower U D q hu) := by
  apply limit.hom_ext
  intro i
  unfold towerCanonical
  erw [Category.assoc,Category.assoc,limit.post_π,limMap_π,← Category.assoc (compare _ _ _),
    compare_proj]
  apply ConcreteCategory.hom_ext
  intro z
  exact (kappa_natural (limit.π D i) hu z).symm

theorem transfer_comparison (hu : iSup U = ⊤) (hc : IsIso (compare U D q))
    (hl : IsIso (comparison (limit D) q hu))
    (hd : ∀ i, IsIso (comparison (D.obj i) q hu)) : IsIso (towerCanonical D q) := by
  have : ∀ i, IsIso ((kappaTower U D q hu).app i) := hd
  have : IsIso (kappaTower U D q hu) := NatIso.isIso_of_isIso_app _
  have : IsIso (comparison (limit D) q hu ≫ towerCanonical D q) := by
    rw [compare_square]
    infer_instance
  exact IsIso.of_isIso_comp_left (comparison (limit D) q hu) _

theorem remark_3_119 (hu : iSup U = ⊤)
    (hA : ∀ p, ML (D ⋙ cochains U p)) (hB : ML (D ⋙ classes U q))
    (hl : IsIso (comparison (limit D) (q+1) hu))
    (hd : ∀ i, IsIso (comparison (D.obj i) (q+1) hu)) :
    IsIso (towerCanonical D (q+1)) :=
  transfer_comparison U D (q+1) hu (remark_3_119_cech U D q hu hA hB) hl hd

theorem remark_3_119_leray
    (hA : ∀ p, ML (D ⋙ cochains U p)) (hB : ML (D ⋙ classes U q))
    (hl : Leray (limit D) U) (hd : ∀ i, Leray (D.obj i) U) :
    IsIso (towerCanonical D (q+1)) :=
  remark_3_119 U D q hl.1 hA hB (theorem_3_79_ii hl _) (fun i ↦ theorem_3_79_ii (hd i) _)

/-- `canonical` has diagram and coefficient universes equal. The present version
allows arbitrary coefficient universes over the small countable indexing category. -/
theorem canonical_tower_eq {Y : TopCat.{0}} (E : ℕᵒᵖ ⥤ AbSheaf Y) :
    towerCanonical E q = canonical E q := rfl

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
