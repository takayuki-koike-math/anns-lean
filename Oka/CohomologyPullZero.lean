module

public import Oka.CohomologyPullNatural

/-! In degree zero the Ext pullback is the restriction of global sections given by the adjunction unit. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CohomologyPull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan ClosedSupport CategoryTheory.Abelian
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (i : TopCat.of X ⟶ TopCat.of Y) {F G : AbSheaf Y}
variable {C C' : ShortComplex (AbSheaf Y)} (h : C.ShortExact)
variable (q : ℕ)

set_option synthInstance.maxHeartbeats 170000
attribute [local instance] CompactTrace.left CompactTrace.right additive

theorem sections_natural (a : F ⟶ G) (x : F.H 0) :
    sections G (Sheaf.H.map a 0 x) = aa a ⊤ (sections F x) :=
  (Sheaf.H.equiv₀_naturality (isTerminalTop (α := Opens Y)) a x).symm

theorem onSections_natural (a : F ⟶ G) (x : ASec F ⊤) :
    onSections i G (aa a ⊤ x) = aa ((inverseImage i).map a) ⊤ (onSections i F x) :=
  ConcreteCategory.congr_hom (congrArg (fun v => v.hom.app (op ⊤))
    ((adjunction i).unit.naturality a)) x

theorem unit_class :
    pull i (integers Y) 0 (Ext.mk₀ (𝟙 _)) = origin i := by
  change (origin i).comp (Ext.mapExactFunctor.{0,0} (inverseImage i)
    (Ext.mk₀ (𝟙 (integers Y)))) (zero_add 0) = _
  rw [Ext.mapExactFunctor_mk₀,CategoryTheory.Functor.map_id,Ext.comp_mk₀_id]

theorem zero (x : F.H 0) :
    sections _ (pull i F 0 x) = onSections i F (sections F x) := by
  obtain ⟨a,rfl⟩ := (Ext.mk₀_bijective (integers Y) F).surjective x
  have r : Sheaf.H.map a 0 (Ext.mk₀ (𝟙 _)) = Ext.mk₀ a := Ext.mk₀_id_comp _
  rw [← r,natural,unit_class,sections_natural,sections_natural,onSections_natural,
    origin,AddEquiv.apply_symm_apply]
end Oka.Grauert.CohomologyPull
