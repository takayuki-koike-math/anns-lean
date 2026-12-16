module

public import ANNS.ChapterII.CechBaseExt

/-! # ANNS II.3.79–81. Maps on Ext with a general morphism of coefficients. Compatibility with every connecting morphism. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.BaseMap

universe u

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext enough
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens X} {n m : ℕ}
    {F F' : AbSheaf X} {G G' : AbSheaf Y} {B : AbSheaf Z}


attribute [local instance] left right additive
variable (f : Y ⟶ X)

abbrev adjoint (a : F ⟶ (push f).obj G) : (inv f).obj F ⟶ G :=
  ((adj f).homEquiv F G).symm a

def pullSheaf (a : F ⟶ (push f).obj G) (n : ℕ) : Hs F n →+ Hs G n :=
  (Sheaf.H.map (adjoint f a) n).comp (extPull f F n)

theorem pullSheaf_section (a : F ⟶ (push f).obj G) (s : S F.obj ⊤) :
    pullSheaf f a 0 ((atTop F).symm s) = (atTop G).symm (sec f a ⊤ s) := by
  rw [pullSheaf,AddMonoidHom.comp_apply,extPull_sec]
  exact (Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens Y)) (adjoint f a)
    (sec f (unit f F) ⊤ s)).trans (congrArg (atTop G).symm (sec_unit f a ⊤ s).symm)

theorem adjoint_square (a : F ⟶ (push f).obj G) (b : F' ⟶ (push f).obj G')
    (k : F ⟶ F') (l : G ⟶ G') (h : k ≫ b = a ≫ (push f).map l) :
    adjoint f a ≫ l = (inv f).map k ≫ adjoint f b :=
  ((adj f).homEquiv_naturality_right_symm a l).symm.trans
    ((congrArg (adjoint f) h.symm).trans ((adj f).homEquiv_naturality_left_symm k b))

theorem map_compose (a : F ⟶ F') {L : AbSheaf X} (b : F' ⟶ L) (x : Hs F n) :
    Sheaf.H.map b n (Sheaf.H.map a n x) = Sheaf.H.map (a ≫ b) n x := by
  change (x.comp (Ext.mk₀ a) (add_zero _)).comp (Ext.mk₀ b) (add_zero _) = _
  rw [Ext.comp_assoc_of_third_deg_zero,Ext.mk₀_comp_mk₀]
  rfl

theorem pullSheaf_square (a : F ⟶ (push f).obj G) (b : F' ⟶ (push f).obj G')
    (k : F ⟶ F') (l : G ⟶ G') (h : k ≫ b = a ≫ (push f).map l) (x : Hs F n) :
    pullSheaf f b n (Sheaf.H.map k n x) = Sheaf.H.map l n (pullSheaf f a n x) := by
  simp only [pullSheaf,AddMonoidHom.comp_apply,extPull_map,map_compose,adjoint_square f a b k l h]

theorem pullSheaf_delta {T : ShortComplex (AbSheaf X)} {R : ShortComplex (AbSheaf Y)}
    (hT : T.ShortExact) (hR : R.ShortExact)
    (a : T.X₁ ⟶ (push f).obj R.X₁) (b : T.X₂ ⟶ (push f).obj R.X₂)
    (c : T.X₃ ⟶ (push f).obj R.X₃) (hab : T.f ≫ b = a ≫ (push f).map R.f)
    (hbc : T.g ≫ c = b ≫ (push f).map R.g) (x : Hs T.X₃ n) :
    pullSheaf f a (n+1) (connectingS hT n x) =
      connectingS hR n (pullSheaf f c n x) := by
  let p : T.map (inv f) ⟶ R :=
    ShortComplex.homMk (adjoint f a) (adjoint f b) (adjoint f c)
      (adjoint_square f a b T.f R.f hab) (adjoint_square f b c T.g R.g hbc)
  rw [pullSheaf,AddMonoidHom.comp_apply,extPull_delta]
  exact (Sheaf.H.δ_naturality n (n+1) rfl (hT.map_of_exact (inv f)) hR p
    (extPull f T.X₃ n x)).symm

end ANNS.ChapterII.OrderedCech.Comparison.BaseMap
