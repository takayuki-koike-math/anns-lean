module

public import ANNS.ChapterII.BasicFunctors
public import ANNS.ChapterII.FreeModuleAdjunction

/-! # ANNS II.3.11. The natural isomorphism induced by the inclusion of generators -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace ANNS.ChapterII

universe u

variable (R : Type u) [Ring R] (S : Type u)

/-- The two Hom functors in II.3.11. Specialize to the complex numbers for Vect. -/
def remark_3_11 :
    example_3_9_covariant ((ModuleCat.free R).obj S) ≅
      forget (ModuleCat.{u} R) ⋙ example_3_9_covariant S :=
  NatIso.ofComponents (fun W ↦ ((example_3_17 R).homEquiv S W).toIso) (by
    intro W W' g
    ext f
    exact (example_3_17 R).homEquiv_naturality_right f g)

theorem remark_3_11_apply {W : ModuleCat.{u} R} (f : (ModuleCat.free R).obj S ⟶ W)
    (s : S) : (show S ⟶ W from (remark_3_11 R S).hom.app W f) s = f (ModuleCat.freeMk s) :=
  example_3_17_homEquiv R f s

theorem remark_3_11_naturality {W W' : ModuleCat.{u} R}
    (f : (ModuleCat.free R).obj S ⟶ W) (g : W ⟶ W') :
    (remark_3_11 R S).hom.app W' (f ≫ g) =
      (remark_3_11 R S).hom.app W f ≫ (forget _).map g :=
  (example_3_17 R).homEquiv_naturality_right f g

end ANNS.ChapterII
