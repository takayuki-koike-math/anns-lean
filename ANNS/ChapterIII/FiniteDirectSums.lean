module

public import ANNS.ChapterIII.ZeroCoherent
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-! # ANNS III.1.39–40. Finite sums of coherent sheaves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Coherence
open ChapterII.SheafModules
open Oka.SiteSections

variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {M : SheafOfModules.{0} R} {U V W : Opens X} {x : X} {I : Type}

open ZeroObject
/-- Coherent modules as a mathlib object property. -/
def coherentModules (R : RingSheaf X) : ObjectProperty (SheafOfModules.{0} R) :=
  Coherent

instance : (coherentModules R).IsClosedUnderIsomorphisms where
  of_iso e h := Coherent.of_iso h e

instance : (coherentModules R).ContainsZero where
  exists_zero := ⟨0,isZero_zero _,coherent_zero R⟩

instance : (coherentModules R).IsClosedUnderBinaryCoproducts := by
  apply ObjectProperty.IsClosedUnderColimitsOfShape.mk'
  rintro _ ⟨F,h⟩
  let X₁ := F.obj ⟨WalkingPair.left⟩
  let X₂ := F.obj ⟨WalkingPair.right⟩
  let e : pair X₁ X₂ ≅ F := Discrete.natIso fun j ↦ by
    rcases j with ⟨_ | _⟩ <;> exact Iso.refl _
  have a : Coherent X₁ := h _
  have b : Coherent X₂ := h _
  exact (a.coprod b).of_iso (HasColimit.isoOfNatIso e)

instance : (coherentModules R).IsClosedUnderFiniteCoproducts :=
  ObjectProperty.IsClosedUnderFiniteCoproducts.mk'

theorem coherent_coproduct [Finite I] (F : I → SheafOfModules.{0} R)
    (h : ∀ i, Coherent (F i)) : Coherent (∐ F) :=
  (coherentModules R).prop_coproduct (f := F) h

local instance : HasFiniteBiproducts (SheafOfModules.{0} R) :=
  HasFiniteBiproducts.of_hasFiniteCoproducts

theorem coherent_directSum [Finite I] (F : I → SheafOfModules.{0} R)
    (h : ∀ i, Coherent (F i)) : Coherent (⨁ F) :=
  (coherent_coproduct F h).of_iso (biproduct.isoCoproduct F).symm

theorem coherent_free (h : CoherentRing R) (I : Type) [Finite I] :
    Coherent (SheafOfModules.free (R := R) I) :=
  coherent_coproduct (fun _ : I ↦ SheafOfModules.unit R) (fun _ ↦ h)

end ANNS.ChapterIII.Coherence
