module

public import ANNSUedaBridge.FormalSpaceInclusion

/-! # ANNS IV.2.18. The residue field is the complex field and the morphism is complex linear -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace FormalSpace
open JetStage


variable {A B : Opens J.base} {p : J.base}

variable (J)

theorem residue_eq (p : J.base) (a b : Stalk J p)
    (e : reduction J p 0 a = reduction J p 0 b) :
    (space J).residue p a = (space J).residue p b := by
  have := jet_nontrivial J p 0
  rw [← sub_eq_zero,← map_sub,remark_3_91]
  change ¬IsUnit (a-b)
  intro u
  have v := u.map (reduction J p 0)
  rw [map_sub,e,sub_self] at v
  exact not_isUnit_zero v

theorem residue_analytic (p : J.base) (a : Stalk J p) :
    ∃ x : LocalRing R p.val, (space J).residue p (Model.entry J p x) =
      (space J).residue p a := by
  obtain ⟨x,h⟩ := Ideal.Quotient.mk_surjective (reduction J p 0 a)
  exact ⟨x,residue_eq J p _ _ ((reduction_entry x 0).trans h)⟩

theorem residue_surj (p : space J) :
    Surjective (((space J).Γevaluation p).hom.comp (scalar J)) := by
  intro c
  let : IsLocalRing ((space J).presheaf.stalk p) := local_stalk J p
  obtain ⟨z,rfl⟩ := IsLocalRing.residue_surjective (R := (space J).presheaf.stalk p) c
  obtain ⟨y,r⟩ := residue_analytic J p z
  obtain ⟨a,ha⟩ := R.residue_surj (J.j p) (R.space.residue (J.j p) y)
  refine ⟨a,?_⟩
  refine (LocallyRingedSpace.Γevaluation_naturality_apply (map J) p (R.scalar a)).symm.trans ?_
  refine (congrArg (LocallyRingedSpace.residueFieldMap (map J) p) ha).trans ?_
  exact (congrArg ((space J).residue p) (stalkMap J p y)).trans r

abbrev object : LocRingSpC := ⟨space J,scalar J,residue_surj J⟩

def inclusionMap : object J ⟶ R := ⟨map J,fun _ => rfl⟩

theorem inclusion_base (p : J.base) : (inclusionMap J).val.base p = p.val := rfl

theorem inclusion_stalk (p : J.base) (x : LocalRing R p.val) :
    (inclusionMap J).val.stalkMap p x = Model.entry J p x := stalkMap J p x

theorem inclusion_injective (h : IsComplexSpace R) (p : J.base) :
    Injective ((inclusionMap J).val.stalkMap p) := by
  intro a b e
  exact entry_injective J p h ((inclusion_stalk J p a).symm.trans (e.trans (inclusion_stalk J p b)))

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
