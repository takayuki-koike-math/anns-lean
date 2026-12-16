module

public import ANNS.ChapterII.CechLifting

/-! # ANNS II.3.79. The normalized comparison and naturality in degree zero -/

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
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 150000

variable {F G L : AbSheaf X} {U : ι → Opens X} {V : κ → Opens X} {n : ℕ}

structure Stage (X : TopCat.{u}) (n : ℕ) where
  k : ∀ (F : AbSheaf X) {ι : Type u} {U : ι → Opens X},
    iSup U = ⊤ → (Hc F U n →+ Hs F n)
  natural : ∀ {F G : AbSheaf X} {ι : Type u} {U : ι → Opens X}
    (f : F ⟶ G) (h : iSup U = ⊤) (z : Hc F U n),
    k G h (hm U f n z) = Sheaf.H.map f n (k F h z)
  refine : ∀ {F : AbSheaf X} {ι κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r : Refinement U V) (h : iSup U = ⊤) (l : iSup V = ⊤) (z : Hc F U n),
    k F l (onH F.obj r n z) = k F h z

theorem aug_cm (U : ι → Opens X) (f : F ⟶ G) (s : S F.obj ⊤) :
    cm U f 0 (augmentation F U s) = augmentation G U (f.hom.app (op ⊤) s) := by
  funext t
  exact ConcreteCategory.congr_hom (f.hom.naturality
    (homOfLE (show meet U t ≤ ⊤ from le_top)).op) s

theorem aug_rep (h : iSup U = ⊤) (s : S F.obj ⊤) :
    (example_3_75 F U h).hom s = cl (F := F) (U := U) (n := 0)
      (augmentation F U s) (augmentation_closed F U s) := by
  let K := complex F.obj U
  simp only [example_3_75,ResolutionCycles.augmentationIso,Iso.trans_hom,asIso_hom,
    ConcreteCategory.comp_apply]
  apply congrArg (K.homologyπ 0)
  apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (K.iCycles 0))
  rw [← ConcreteCategory.comp_apply,liftCycles_i]
  exact (K.i_cyclesMk _ _ _ _).symm

theorem zero_nat (f : F ⟶ G) (h : iSup U = ⊤) (z : Hc F U 0) :
    (comparisonZero G h).hom (hm U f 0 z) =
      Sheaf.H.map f 0 ((comparisonZero F h).hom z) := by
  obtain ⟨s,rfl⟩ := (ModuleCat.epi_iff_surjective (example_3_75 F U h).hom).mp inferInstance z
  have he : hm U f 0 ((example_3_75 F U h).hom s) =
      (example_3_75 G U h).hom (f.hom.app (op ⊤) s) := by
    rw [aug_rep,cl_cm,aug_rep]
    exact cl_eq_mk _ _ _ _ (aug_cm U f s)
  rw [he]
  have calc₀ (F : AbSheaf X) (t : S F.obj ⊤) :
      (comparisonZero F h).hom ((example_3_75 F U h).hom t) =
      (Sheaf.H.equiv₀.{u} F (isTerminalTop (α := Opens X))).symm t := by
    change (comparisonZero F h).hom ((sectionsIso F h).hom t) = _
    rw [← ConcreteCategory.comp_apply,comparisonZero,Iso.trans_hom,Iso.symm_hom,
      Iso.hom_inv_id_assoc]
    rfl
  rw [calc₀,calc₀]
  exact (Sheaf.H.equiv₀_symm_naturality _ _ _).symm

theorem zero_refine_apply (F : AbSheaf X) (r : Refinement U V) (h : iSup U = ⊤)
    (l : iSup V = ⊤) (z : Hc F U 0) :
    (comparisonZero F l).hom.hom (onH F.obj r 0 z) = (comparisonZero F h).hom.hom z := by
  have he := comparisonZero_refine F h l r
  have hh := ConcreteCategory.congr_hom he z
  rw [ConcreteCategory.comp_apply] at hh
  exact hh

def base (X : TopCat.{u}) : Stage X 0 where
  k F _ _ h := (comparisonZero F h).hom.hom
  natural f h z := zero_nat f h z
  refine {F} _ _ _ _ r h l z :=
    zero_refine_apply F r h l z

end Comparison

end OrderedCech

end ANNS.ChapterII
