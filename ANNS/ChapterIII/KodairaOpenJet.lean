module

public import ANNS.ChapterIII.KodairaOpenSections
public import ANNS.ChapterIII.ModelStalk

/-! # ANNS III.2.136. Comparison of frames on the actual stalks and their first jets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge
variable {L L' : HolBundle.Object A 1}
  {M M' : HolBundle.Object (A.openAtlas U) 1} {y : U} {D : Opens U}

namespace AlongOpen

variable (a : AlongOpen L M)


def incl (A : Atlas X) (U : Opens X) : (A.openAtlas U).object ⟶ A.object :=
  Atlas.morphism (Lift.projection A U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph)

theorem isOpenIncl (A : Atlas X) (U : Opens X) :
    LocallyRingedSpace.IsOpenImmersion (incl A U).val :=
  Atlas.immersion _ U.isOpen.isOpenEmbedding_subtypeVal (Lift.reflects _ _)

def localEquiv (A : Atlas X) (y : U) :
    LocalRing A.object y.val ≃+* LocalRing (A.openAtlas U).object y := by
  let _ := isOpenIncl A U
  exact openStalk (incl A U) y

theorem first_ideal (z : LocalRing A.object y.val) :
    localEquiv A y z ∈ maximal (A.openAtlas U) y ^ 2 ↔ z ∈ maximal A y.val ^ 2 := by
  let e := localEquiv A y
  have h : Ideal.comap e (maximal (A.openAtlas U) y) = maximal A y.val := by
    apply Ideal.ext
    intro w
    rw [Ideal.mem_comap]
    change ¬ IsUnit (e w) ↔ ¬ IsUnit w
    apply not_congr
    exact ⟨fun hw => (e.symm_apply_apply w) ▸ hw.map e.symm,fun hw => hw.map e⟩
  change z ∈ Ideal.comap e (maximal (A.openAtlas U) y ^ 2) ↔ _
  rw [← Ideal.map_symm,Ideal.map_pow,Ideal.map_symm,h]

theorem lift_coefficient (hu : IsClosed (U : Set X)) (e : L.data.Frame T)
    (hy : y.val ∈ T) (t : sec M.sheaf ⊤) :
    localEquiv A y (coefficient L e hy (a.liftSection hu t) 0) =
      coefficient M (a.frame e) (show y ∈ window U T from hy) t 0 := by
  let s := readSection L e le_rfl (resM le_top (a.liftSection hu t)) 0
  let r := readSection M (a.frame e) le_rfl (resM le_top t) 0
  have he : ((incl A U).val.c.app (op T) s : (A.openAtlas U).Ring (window U T)) = r := by
    apply Subtype.ext
    funext z
    exact (Atlas.pullback (incl A U) T s z).trans (a.lift_read hu e t (y := z.val) z.property)
  refine (PresheafedSpace.stalkMap_germ_apply (incl A U).val.toHom T y hy s).trans ?_
  exact congrArg ((A.openAtlas U).object.space.presheaf.germ (window U T) y hy) he

include a in
theorem lift_jet (hu : IsClosed (U : Set X)) (h : Interpolates M)
    (e : L.data.Frame T) (hy : y.val ∈ T) (z : LocalRing A.object y.val) :
    ∃ t : sec L.sheaf ⊤,coefficient L e hy t 0 - z ∈ maximal A y.val ^ 2 := by
  obtain ⟨t,ht⟩ := h.jet (a.frame e) (show y ∈ window U T from hy)
    (Ideal.Quotient.mk _ (localEquiv A y z))
  refine ⟨a.liftSection hu t, (first_ideal (y := y) _).mp ?_⟩
  rw [map_sub,lift_coefficient]
  exact Ideal.Quotient.eq.mp ht

end AlongOpen

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
