module

public import ANNS.ChapterII.CechComparisonKernel

/-! # ANNS II.3.79(iii). Detecting the kernel in the filtered colimit -/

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

abbrev Global (F : AbSheaf X) (n : ℕ) := definition_3_77 F.obj n

theorem global_rep (F : AbSheaf X) (n : ℕ) (z : Global F n) :
    ∃ (D : Cover X) (y : Hc F D.family n), leg F.obj n D.total y = z := by
  obtain ⟨D,y,rfl⟩ := Concrete.colimit_exists_rep (diagram F.obj n) z
  exact ⟨D,y,by rw [leg_small]; rfl⟩

theorem global_zero_refine (F : AbSheaf X) (n : ℕ) (hu : iSup U = ⊤)
    (z : Hc F U n) (hz : leg F.obj n hu z = 0) :
    ∃ (D : Cover X) (r : Refinement U D.family), onH F.obj r n z = 0 := by
  let B := Cover.ofFamily U hu
  let r := Cover.fromFamily hu
  let w : (diagram F.obj n).obj B := pullH F.obj n r z
  have e : colimit.ι (diagram F.obj n) B w = colimit.ι (diagram F.obj n) B 0 :=
    hz.trans (map_zero _).symm
  obtain ⟨D,i,j,he⟩ := Concrete.colimit_exists_of_rep_eq.{u,u,u} (diagram F.obj n) _ _ e
  rw [map_zero] at he
  refine ⟨D,r.comp (Cover.choose i),?_⟩
  rw [onH_comp,ConcreteCategory.comp_apply]
  exact he

theorem leg_apply (F : AbSheaf X) (n : ℕ) (hu : iSup U = ⊤) (hv : iSup V = ⊤)
    (r : Refinement U V) (z : Hc F U n) :
    leg F.obj n hv (onH F.obj r n z) = leg F.obj n hu z := by
  have e := ConcreteCategory.congr_hom (leg_refine F.obj n hu hv r) z
  rw [ConcreteCategory.comp_apply] at e
  exact e

theorem colimit_zero (F : AbSheaf X) (n : ℕ) (hu : iSup U = ⊤) (hv : iSup V = ⊤)
    (r : Refinement U V) (z : Hc F U n) (hz : onH F.obj r n z = 0) :
    leg F.obj n hu z = 0 := by
  rw [← leg_apply F n hu hv r,hz]
  exact map_zero _

theorem global_onto_criterion (F : AbSheaf X) (n : ℕ) :
    Function.Surjective (globalMap F n) ↔
    ∀ y : Hs F n, ∃ (D : Cover X) (z : Hc F D.family n), kappa F n D.total z = y := by
  constructor
  · intro h y
    obtain ⟨w,rfl⟩ := h y
    obtain ⟨D,z,rfl⟩ := global_rep F n w
    exact ⟨D,z,(global_apply F n D.total z).symm⟩
  · intro h y
    obtain ⟨D,z,rfl⟩ := h y
    exact ⟨leg F.obj n D.total z,global_apply F n D.total z⟩

end Comparison

end OrderedCech

end ANNS.ChapterII
