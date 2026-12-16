module

public import Oka.ClosedSupportExtension

/-! For a supported abelian sheaf the adjunction unit to the direct image of the ordinary inverse image is invertible. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedSupport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {F G : AbSheaf X} {f : TopCat.of X ⟶ TopCat.of Y}
variable {L N : AbSheaf Y} {U V W : Opens Y} {D P Q : Opens X}
variable (h : Topology.IsClosedEmbedding f)


abbrev inverseImage (f : TopCat.of X ⟶ TopCat.of Y) :=
  TopCat.Sheaf.pullback AddCommGrpCat.{0} f

abbrev adjunction (f : TopCat.of X ⟶ TopCat.of Y) :
    inverseImage f ⊣ directAb f :=
  TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} f

include h in
theorem unit_iso (hs : Supported f L) :
    IsIso ((adjunction f).unit.app L) := by
  have := full h
  have := faithful h
  have := toAmbient_iso h hs
  exact (adjunction f).isIso_unit_app_of_iso (asIso (toAmbient h hs)).symm

def recovery (h : Topology.IsClosedEmbedding f) (hs : Supported f L) :
    L ≅ (directAb f).obj ((inverseImage f).obj L) :=
  let _ := unit_iso h hs
  asIso ((adjunction f).unit.app L)

theorem recovery_natural (hs : Supported f L) (ht : Supported f N) (a : L ⟶ N) :
    a ≫ (recovery h ht).hom =
      (recovery h hs).hom ≫ (directAb f).map ((inverseImage f).map a) :=
  (adjunction f).unit.naturality a

def isoH (e : L ≅ N) (q : ℕ) : L.H q ≃+ N.H q where
  toFun := Sheaf.H.map e.hom q
  invFun := Sheaf.H.map e.inv q
  left_inv x := by rw [← Sheaf.H.map_comp_apply,e.hom_inv_id,Sheaf.H.map_id_apply]
  right_inv x := by rw [← Sheaf.H.map_comp_apply,e.inv_hom_id,Sheaf.H.map_id_apply]
  map_add' := map_add _

end Oka.Grauert.ClosedSupport
