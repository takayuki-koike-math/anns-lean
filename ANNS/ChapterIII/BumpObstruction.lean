module

public import ANNS.ChapterIII.BumpExhaustion

/-! # ANNS III.2.181. The obstruction to splitting two holomorphic sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping

open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open CategoryTheory.Abelian
open Set
attribute [local instance] has_ext
variable {X : TopCat.{0}} {F G : AbSheaf X} {U V W T : Opens X} {n : ℕ}

/-- Degree zero of the ambient Ext groups, with the given evaluations. -/
def zeroth (F : AbSheaf X) (U : Opens X) : ambient F U 0 ≃+ S F.obj U :=
  Ext.addEquiv₀.trans
    { sectionsEquiv U F with
      map_add' := by
        intro f g
        have e (v : generator U ⟶ F) : sectionsEquiv U F v =
            v.hom.app (op U) (sectionsEquiv U _ (𝟙 _)) := by
          simpa only [Category.id_comp] using sections_naturality U (𝟙 _) v
        change sectionsEquiv U F (f + g) = _
        rw [e (f + g)]
        exact congrArg₂ (· + ·) (e f).symm (e g).symm }

theorem zeroth_mk (f : generator U ⟶ F) :
    zeroth F U (Ext.mk₀ f) = sectionsEquiv U F f :=
  congrArg (sectionsEquiv U F) (Ext.homEquiv₀.apply_symm_apply f)

theorem zeroth_res (i : U ≤ V) (x : ambient F V 0) :
    zeroth F U (Along.restriction i x) = res F.obj i (zeroth F V x) := by
  obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  rw [Along.restriction,Ext.mk₀_comp_mk₀,zeroth_mk,zeroth_mk,restriction_zero_degree]

theorem zeroth_map (g : F ⟶ G) (x : ambient F U 0) :
    zeroth G U (x.comp (Ext.mk₀ g) (add_zero _)) = g.hom.app (op U) (zeroth F U x) := by
  obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  rw [Ext.mk₀_comp_mk₀,zeroth_mk,zeroth_mk,sections_naturality]

def obstruction (F : AbSheaf X) (U V : Opens X) :
    S F.obj (U ⊓ V) →+ ambient F (U ⊔ V) 1 :=
  ((Opens.mayerVietorisSquare U V).δ F 0 1 rfl).hom.comp (zeroth F (U ⊓ V)).symm.toAddMonoidHom

theorem obstruction_natural (g : F ⟶ G) (x : S F.obj (U ⊓ V)) :
    obstruction G U V (g.hom.app _ x) =
      (obstruction F U V x).comp (Ext.mk₀ g) (add_zero _) := by
  let y := (zeroth F (U ⊓ V)).symm x
  have e : (zeroth G (U ⊓ V)).symm (g.hom.app _ x) =
      y.comp (Ext.mk₀ g) (add_zero _) := by
    apply (zeroth G _).injective
    rw [AddEquiv.apply_symm_apply,zeroth_map,show zeroth F _ y = x from
      (zeroth F _).apply_symm_apply _]
  let a := (Opens.mayerVietorisSquare U V).shortComplex_shortExact.extClass
  change a.comp ((zeroth G (U ⊓ V)).symm (g.hom.app _ x)) (by decide : 1+0=1) =
    (a.comp y (by decide : 1+0=1)).comp _ _
  rw [e,Ext.comp_assoc_of_third_deg_zero]

end ANNS.ChapterIII.Bumping
