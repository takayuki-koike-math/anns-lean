module

public import ANNSUedaBridge.FormalAmbientMonoMono

/-! # ANNS IV.2.23. Uniqueness and transitivity of the comparison over the base -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalPrinciple.Change.FormalSpace.Support

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence LocRingSpC
open JetStage Tower

variable {R S T : LocRingSpC} {J D : DefiningIdeal R}
    {m n : ℕ}

variable (r : IsComplexSpace R) (hj : J.IsCoherent) (hd : D.IsCoherent)
    (e : J.support = D.support)

include r hj hd e in
/-- Uniqueness of the isomorphism of IV.2.23 already follows from
commutation with the ambient maps. -/
theorem proposition_2_23_unique :
    ∃! u : object J ≅ object D, u.hom ≫ inclusionMap D = inclusionMap J :=
  ⟨iso r hj hd e,hom_over r hj hd e,
    fun u h => Iso.ext (over_unique r hj hd e u.hom h)⟩

theorem unique_in_slice (v : Over.mk (inclusion r hj) ≅ Over.mk (inclusion r hd)) :
    v = proposition_2_23 r hj hd e := by
  have : Mono (inclusion r hd) := inclusion_mono r hd
  apply Iso.ext
  apply Over.OverMorphism.ext
  apply (cancel_mono (inclusion r hd)).mp
  exact (Over.w v.hom).trans (Over.w (proposition_2_23 r hj hd e).hom).symm

theorem compare_refl :
    iso r hj hj rfl = Iso.refl (object J) := by
  symm
  exact Iso.ext (over_unique r hj hj rfl _ (Category.id_comp _))

theorem compare_symm :
    iso r hd hj e.symm = (iso r hj hd e).symm := by
  symm
  exact Iso.ext (over_unique r hd hj e.symm _ (inv_over r hj hd e))

theorem compare_trans {K : DefiningIdeal R} (hk : K.IsCoherent)
    (v : D.support = K.support) :
    iso r hj hd e ≪≫ iso r hd hk v = iso r hj hk (e.trans v) := by
  apply Iso.ext
  apply over_unique r hj hk (e.trans v)
  rw [Iso.trans_hom,Category.assoc,hom_over,hom_over]

end FormalPrinciple.Change.FormalSpace.Support
end
end ANNS.ChapterIV.JetTopology
