module

public import ANNS.ChapterII.CompactTheta
public import ANNS.ChapterII.CechGlobalComparison

/-! # ANNS II.3.79–81. Sections and restrictions along a map of spaces with coefficients. -/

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


abbrev push (f : Y ⟶ X) := TopCat.Sheaf.pushforward AddCommGrpCat.{u} f
abbrev inv (f : Y ⟶ X) := TopCat.Sheaf.pullback AddCommGrpCat.{u} f
abbrev adj (f : Y ⟶ X) := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f

abbrev pre (f : Y ⟶ X) (D : Opens X) := (Opens.map f).obj D
abbrev family (f : Y ⟶ X) (U : ι → Opens X) := pre f ∘ U
theorem cover (f : Y ⟶ X) (hu : iSup U = ⊤) : iSup (family f U) = ⊤ := by
  unfold family pre
  rw [← Opens.map_iSup,hu]
  rfl

theorem mono (f : Y ⟶ X) {D C : Opens X} (h : D ≤ C) : pre f D ≤ pre f C := fun _ hx ↦ h hx

def over (f : Y ⟶ X) (r : Refinement U V) : Refinement (family f U) (family f V) :=
  ⟨r.index,fun i ↦ mono f (r.le i)⟩

variable (f : Y ⟶ X) (a : F ⟶ (push f).obj G)

abbrev sec (D : Opens X) : S F.obj D →+ S G.obj (pre f D) :=
  (a.hom.app (op D)).hom

theorem sec_res {D C : Opens X} (h : D ≤ C) (s : S F.obj C) :
    sec f a D (res F.obj h s) = res G.obj (mono f h) (sec f a C s) :=
  ConcreteCategory.congr_hom (a.hom.naturality (homOfLE h).op) s

theorem sec_square (b : F' ⟶ (push f).obj G') (k : F ⟶ F') (l : G ⟶ G')
    (h : k ≫ b = a ≫ (push f).map l) (D : Opens X) (s : S F.obj D) :
    sec f b D (k.hom.app (op D) s) = l.hom.app (op (pre f D)) (sec f a D s) :=
  ConcreteCategory.congr_hom (congrArg (fun t ↦ t.hom.app (op D)) h) s

abbrev unit (F : AbSheaf X) := (adj f).unit.app F

theorem sec_unit (D : Opens X) (s : S F.obj D) :
    sec f a D s =
      ((adj f).homEquiv F G |>.symm a).hom.app (op (pre f D)) (sec f (unit f F) D s) := by
  have h : a = unit f F ≫ (push f).map (((adj f).homEquiv F G).symm a) :=
    ((adj f).homEquiv F G).apply_symm_apply a |>.symm
  exact ConcreteCategory.congr_hom (congrArg (fun t ↦ t.hom.app (op D)) h) s

end ANNS.ChapterII.OrderedCech.Comparison.BaseMap
