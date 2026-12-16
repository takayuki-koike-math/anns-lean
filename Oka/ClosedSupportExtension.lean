module

public import Oka.ClosedSupportRestriction
public import Oka.ClosedSupportFull
public import Mathlib.Topology.Sheaves.Functors

/-! The canonical restriction from the largest open is invertible for supported sheaves. The direct image recovers the ambient sheaf. -/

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


theorem off (x : X) : f x ∉ wide h ⊥ :=
  fun hx => (wide_on h ⊥ x).mp hx

theorem wide_join (U : Opens Y) : wide h (pre f U) = U ⊔ wide h ⊥ := by
  apply le_antisymm _ (sup_le (le_wide h U) (wide_mono h bot_le))
  intro y hy
  by_cases e : y ∈ range f
  · obtain ⟨x,rfl⟩ := e
    exact Or.inl ((wide_on h _ x).mp hy)
  exact Or.inr ((wide_mem h _ _).mpr fun x hx => False.elim (e ⟨x,hx⟩))

theorem join_bijective (hs : Supported f L) (hw : ∀ x, f x ∉ W) :
    Function.Bijective (rr L (le_sup_left (a := U) (b := W))) := by
  constructor
  · intro s t e
    exact eq_two L s t e ((hs W hw _).trans (hs W hw _).symm)
  · intro s
    obtain ⟨t,ht,_⟩ := glue_two L s (0 : ASec L W) (by
      rw [map_zero]
      exact hs (U ⊓ W) (fun x hx => hw x hx.2) _)
    exact ⟨t,ht⟩

theorem bijective (hs : Supported f L) (U : Opens Y) :
    Function.Bijective (rr L (le_wide h U)) := by
  suffices ∀ (V : Opens Y) (i : U ≤ V), V = U ⊔ wide h ⊥ → Function.Bijective (rr L i) from
    this _ _ (wide_join h U)
  rintro _ _ rfl
  exact join_bijective hs (off h)

def toAmbient (h : Topology.IsClosedEmbedding f) (hs : Supported f L) :
    (directAb f).obj (restrict h L hs) ⟶ L where
  hom := {
    app V := AddCommGrpCat.ofHom (rr L (le_wide h V.unop))
    naturality U V i := by
      ext x
      change rr L (le_wide h V.unop) (rr L (wide_mono h (pre_le f i.unop.le)) x) =
        rr L i.unop.le (rr L (le_wide h U.unop) x)
      rw [rr_rr,rr_rr] }

theorem toAmbient_iso (hs : Supported f L) : IsIso (toAmbient h hs) := by
  have : ∀ V, IsIso ((toAmbient h hs).hom.app V) :=
    fun V => (ConcreteCategory.isIso_iff_bijective _).mpr (bijective h hs V.unop)
  have : IsIso ((CategoryTheory.sheafToPresheaf _ _).map (toAmbient h hs)) :=
    NatIso.isIso_of_isIso_app (toAmbient h hs).hom
  exact isIso_of_reflects_iso (toAmbient h hs) (CategoryTheory.sheafToPresheaf _ _)

end Oka.Grauert.ClosedSupport
