module

public import ANNS.ChapterII.RingedBasics

/-! # ANNS III.2.8(ii). The presheaf of ring quotients by the sectionwise kernels -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry.RingQuotient

open AlgebraicGeometry ANNS.ChapterII.Ringed TopCat.Presheaf Filter
open scoped Topology Classical

variable {X Y : TopCat.{0}} {F G : X.Presheaf CommRingCat.{0}} (φ : F ⟶ G)

abbrev ker (U : (Opens X)ᵒᵖ) : Ideal (F.obj U) := RingHom.ker (φ.app U).hom

theorem compatible {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    ker φ U ≤ Ideal.comap (F.map i).hom (ker φ V) := by
  intro a ha
  change (φ.app V).hom ((F.map i).hom a) = 0
  exact (ConcreteCategory.congr_hom (φ.naturality i) a).trans
    (by change (G.map i).hom ((φ.app U).hom a) = 0; rw [show (φ.app U).hom a = 0 from ha,map_zero])

def presheaf : X.Presheaf CommRingCat.{0} where
  obj U := CommRingCat.of (F.obj U ⧸ ker φ U)
  map {U V} i := CommRingCat.ofHom (Ideal.quotientMap _ (F.map i).hom (compatible φ i))
  map_id U := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective s
    change Ideal.quotientMap _ _ (compatible φ (𝟙 U)) (Ideal.Quotient.mk _ a) = _
    rw [Ideal.quotientMap_mk,F.map_id]
    rfl
  map_comp {U V W} i j := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective s
    change Ideal.quotientMap _ _ (compatible φ (i ≫ j)) (Ideal.Quotient.mk _ a) =
      Ideal.quotientMap _ _ (compatible φ j)
        (Ideal.quotientMap _ _ (compatible φ i) (Ideal.Quotient.mk _ a))
    rw [Ideal.quotientMap_mk,Ideal.quotientMap_mk,Ideal.quotientMap_mk,F.map_comp]
    rfl

def project : F ⟶ presheaf φ where
  app U := CommRingCat.ofHom (Ideal.Quotient.mk (ker φ U))
  naturality _ _ _ := by ext; rfl

def lift : presheaf φ ⟶ G where
  app U := CommRingCat.ofHom (RingHom.kerLift (φ.app U).hom)
  naturality U V i := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I := ker φ U) s
    exact ConcreteCategory.congr_hom (φ.naturality i) a

theorem factor : project φ ≫ lift φ = φ := by
  ext
  rfl

theorem injective (U : Opens X) : Function.Injective ((lift φ).app (op U)) :=
  RingHom.kerLift_injective _

end ANNS.ChapterIII.ComplexGeometry.RingQuotient
