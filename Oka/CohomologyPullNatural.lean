module

public import Oka.CohomologyPullOrigin

/-! Naturality of pullback on ordinary sheaf cohomology, including connecting homomorphisms. -/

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

theorem natural (a : F ⟶ G) (x : F.H q) :
    pull i G q (Sheaf.H.map a q x) =
      Sheaf.H.map ((inverseImage i).map a) q (pull i F q x) := by
  change (origin i).comp
    (Ext.mapExactFunctor.{0,0} (inverseImage i) (x.comp (Ext.mk₀ a) (add_zero _))) (zero_add _) = _
  rw [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_mk₀,← Ext.comp_assoc_of_third_deg_zero]
  rfl

theorem delta (x : C.X₃.H q) :
    pull i C.X₁ (q+1) (Sheaf.H.δ h q (q+1) rfl x) =
      Sheaf.H.δ (CohomologyPull.exact i h) q (q+1) rfl (pull i C.X₃ q x) := by
  change (origin i).comp
    (Ext.mapExactFunctor.{0,0} (inverseImage i) (x.comp h.extClass rfl)) (zero_add _) = _
  rw [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_extClass,
    ← Ext.comp_assoc _ _ _ (zero_add q) rfl (by omega : 0+q+1=q+1)]
  rfl
end Oka.Grauert.CohomologyPull
