module

public import ANNS.ChapterII.ProjectiveCechFunctor

/-! # ANNS II.3.119, equation (89). The canonical isomorphism of complexes -/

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

variable (U : ι → Opens X) (D : ℕᵒᵖ ⥤ AbSheaf X)

instance cochains_preserve (p : ℕ) : PreservesLimit D (cochains U p) :=
  preserves_cochains U D p

instance cech_preserve : PreservesLimit D (cechAb U) :=
  ⟨fun h ↦ ⟨isLimitOfEval _ _ (fun i ↦ isLimitOfPreserves (cochains U i) h)⟩⟩

def termIso (p : ℕ) :
    (cochains U p).obj (limit D) ≅ limit (D ⋙ cochains U p) :=
  preservesLimitIso (cochains U p) D

/-- The differential is retained, so (89) is a cochain isomorphism.
No finiteness of the index set or Mittag-Leffler condition is used. -/
def equation_89 :
    (cechAb U).obj (limit D) ≅ limit (D ⋙ cechAb U) :=
  preservesLimitIso (cechAb U) D

theorem equation_89_proj (i : ℕᵒᵖ) :
    (equation_89 U D).hom ≫ limit.π (D ⋙ cechAb U) i = (cechAb U).map (limit.π D i) :=
  preservesLimitIso_hom_π (cechAb U) D i

def compare (q : ℕ) : (classes U q).obj (limit D) ⟶ limit (D ⋙ classes U q) :=
  limit.post D (classes U q)

theorem compare_proj (q : ℕ) (i : ℕᵒᵖ) :
    compare U D q ≫ limit.π (D ⋙ classes U q) i = (classes U q).map (limit.π D i) :=
  limit.post_π D (classes U q) i

theorem compare_apply (q : ℕ) (i : ℕᵒᵖ) (z : Hc (limit D) U q) :
    limit.π (D ⋙ classes U q) i (compare U D q z) = hm U (limit.π D i) q z :=
  ConcreteCategory.congr_hom (compare_proj U D q i) z

theorem term_apply (q : ℕ) (i : ℕᵒᵖ) (a : A (limit D) U q) :
    limit.π (D ⋙ cochains U q) i ((termIso U D q).hom a) = cm U (limit.π D i) q a :=
  ConcreteCategory.congr_hom (preservesLimitIso_hom_π (cochains U q) D i) a

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
