module

public import ANNS.ChapterII.InternalHomBidual
public import ANNS.ChapterII.RankDescentLocalIso
public import ANNS.ChapterII.RankDescentDual

/-! # ANNS II.3.103. Reflexivity for arbitrary finite local rank, including unbounded ranks. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.RankDescent

open Modules Descent Descent.Frame
open Matrix
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P : Modules.Mod X} {r s t : ℕ}

open InternalHom (dual bidual eval)

namespace Triv
variable (e : Triv M U r)

theorem bidual_coord (h : T ≤ U) (s : sec M T) :
    e.dual.dual.coord h ((bidual M).val.app (op T) s) = e.coord h s := by
  funext i
  rw [dual_coord,InternalHom.bidual_apply,Framing.resM_id,e.evaluation h,
    basis,LinearEquiv.apply_symm_apply,single_dotProduct,one_mul]

include e in
theorem bidual_bijective (h : T ≤ U) :
    Function.Bijective ((bidual M).val.app (op T)) := by
  have he : ⇑((bidual M).val.app (op T)) =
      ⇑((e.coord h).trans (e.dual.dual.coord h).symm) := by
    funext s
    apply (e.dual.dual.coord h).injective
    rw [bidual_coord,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rw [he]
  exact LinearEquiv.bijective _

end Triv

theorem bidual_isIso (h : FiniteLocallyFree M) : IsIso (bidual M) := by
  obtain ⟨B,hb,c⟩ := InternalHom.cover (InternalHom.framed h)
  apply isIso_of_local (bidual M) B hb
  intro x T k
  obtain ⟨I,hI,⟨e⟩⟩ := c x
  let := Fintype.ofFinite I
  exact (Triv.reindex e (Fintype.equivFin I)).bidual_bijective k

def bidualIso (h : FiniteLocallyFree M) : M ≅ dual (dual M) :=
  letI := bidual_isIso h
  asIso (bidual M)

theorem bidualIso_natural (h : FiniteLocallyFree M) (k : FiniteLocallyFree N) (v : M ⟶ N) :
    v ≫ (bidualIso k).hom = (bidualIso h).hom ≫ InternalHom.dualMap (InternalHom.dualMap v) :=
  InternalHom.bidual_natural v

end ANNS.ChapterII.Ringed.RankDescent
