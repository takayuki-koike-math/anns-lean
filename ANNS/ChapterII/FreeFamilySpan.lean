module

public import ANNS.ChapterII.FreeFamilySlice

/-! # ANNS II.3.103, Stacks 01C6. A local epimorphism yields a spanning family of germs. -/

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

def gens (hx : x ∈ U) (i : I) := germ M hx (family g i)

theorem finite_expansion (V : Over U) (v : (localFree U I).val.obj (op V)) (s : Finset I)
    (h : (cut U s).val.app (op V) v = v) (hx : x ∈ V.left) :
    germ M hx (applyAt g V v) =
      ∑ i ∈ s, germR hx (coord V i v) • gens g (V.hom.le hx) i := by
  conv => lhs; rw [← h,cut_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [applyAt_gen,germ_smul,germ_res]
  rfl

theorem germ_mem (V : Over U) (v : (localFree U I).val.obj (op V)) (hx : x ∈ V.left) :
    germ M hx (applyAt g V v) ∈ Submodule.span (X.presheaf.stalk x)
      (Set.range (gens g (V.hom.le hx))) := by
  obtain ⟨D,k,hd,s,hs⟩ := support_near V x hx v
  rw [← germ_res k.left.le _ hd,← applyAt_natural,finite_expansion g D _ s (hs s le_rfl) hd]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem span [Epi g] (hx : x ∈ U) :
    Submodule.span (X.presheaf.stalk x) (Set.range (gens g hx)) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨V,k,hv,a,rfl⟩ := rep hx z
  obtain ⟨D,n,hd,b,hb⟩ := (epi_iff_lift g).mp inferInstance (Over.mk (homOfLE k)) a x hv
  let l : D.left ≤ V := n.left.le
  rw [← germ_res l a hd,← show applyAt g D b = resM l a from hb]
  exact germ_mem g D b hd

theorem finite [Finite I] [Epi g] (hx : x ∈ U) :
    Module.Finite (X.presheaf.stalk x) (stalk M x) :=
  Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨_, Set.finite_range _,span g hx⟩)

end ANNS.ChapterII.Ringed.FreeGerms.Family
