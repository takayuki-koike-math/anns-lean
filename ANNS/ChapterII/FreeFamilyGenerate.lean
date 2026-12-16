module

public import ANNS.ChapterII.FreeFamilySpan

/-! # ANNS II.3.103, Stacks 01C6. Stalkwise generation suffices for arbitrary index sets. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms.Family

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}

variable (g : localFree U I ⟶ M.over U)

def Spans : Prop :=
  ∀ (x : X) (hx : x ∈ U), Submodule.span (X.presheaf.stalk x) (Set.range (gens g hx)) = ⊤

theorem lift (h : Spans g) (V : Over U) (a : sec M V.left) (hx : x ∈ V.left) :
    ∃ (D : Over U) (k : D ⟶ V), x ∈ D.left ∧ ∃ b, applyAt g D b = resM k.left.le a := by
  have hs := h x (V.hom.le hx)
  rw [← Finsupp.range_linearCombination,LinearMap.range_eq_top] at hs
  obtain ⟨t,ht⟩ := hs (germ M hx a)
  rw [Finsupp.linearCombination_apply,Finsupp.sum,← Finset.sum_attach] at ht
  obtain ⟨W,l,hw,r,hr⟩ := simultaneous hx (fun i : t.support ↦ t i)
  let E := Over.mk (homOfLE (l.trans V.hom.le))
  let b := ∑ i : t.support, gen E (i : I) (r i)
  have he : germ M hw (applyAt g E b) = germ M hx a := by
    unfold b
    rw [map_sum,map_sum]
    refine (Finset.sum_congr rfl ?_).trans ht
    intro i _
    rw [applyAt_gen,germ_smul,germ_res]
    exact congrArg (· • gens g (V.hom.le hx) i) (hr i)
  obtain ⟨T,hd,m,n,hh⟩ := equal_after hw hx _ _ he
  let D := Over.mk (homOfLE (n.trans V.hom.le))
  let w : D ⟶ V := Over.homMk (homOfLE n)
  let d : D ⟶ E := Over.homMk (homOfLE m)
  exact ⟨D,w,hd,(localFree U I).val.map d.op b,(applyAt_natural g d b).trans hh⟩

theorem epi_iff : Epi g ↔ Spans g :=
  ⟨fun _ _ hx ↦ span g hx,fun h ↦ (epi_iff_lift g).mpr (fun V a _ hx ↦ lift g h V a hx)⟩

end ANNS.ChapterII.Ringed.FreeGerms.Family
