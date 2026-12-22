module

public import ANNSUedaBridge.FormalCylinderScalar

/-! # ANNS IV.2.10. The value at a point is the value of the constant coefficient -/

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
namespace FormalCylinder

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

open Oka.AnalyticSheaf
open FormalDisc
variable {d r : ℕ} {U : Opens (E d)} {V W : Opens U}

/-- Any character that fixes scalars on a complex local ringed space is
its prescribed residue map. -/
theorem character {R : LocRingSpC} (p : R.space) (f : LocalRing R p →+* ℂ)
    (hf : ∀ a, f (LocalCoordinates.scalar R p a) = a) (b : LocalRing R p) :
    R.germValue p b = f b := by
  have v : R.germValue p (b - LocalCoordinates.scalar R p (f b)) = 0 := by
    rw [R.germValue_eq_zero]
    change ¬ IsUnit (b - LocalCoordinates.scalar R p (f b))
    intro h
    have t := (h.map f).ne_zero
    rw [map_sub,hf,sub_self] at t
    exact t rfl
  rwa [map_sub,LocalCoordinates.scalar_value,sub_eq_zero] at v

def residue (p : Center U r) : LocalRing (space U r) p →+* ℂ :=
  Oka.HolGerm.value.comp (MvPowerSeries.constantCoeff.comp (germSeries p))

theorem residue_scalar (p : Center U r) (a : ℂ) :
    residue p (LocalCoordinates.scalar (space U r) p a) = a := by
  rw [residue,RingHom.comp_apply,RingHom.comp_apply,germSeries_scalar,
    MvPowerSeries.constantCoeff_C]
  rfl

theorem germ_value (p : Center U r) (b : LocalRing (space U r) p) :
    (space U r).germValue p b = Oka.HolGerm.value (MvPowerSeries.constantCoeff (germSeries p b)) :=
  character (R:=space U r) p (residue p) (residue_scalar p) b

theorem section_value (s : Sec V r) (z : V) :
    (space U r).value (up r z) s =
      Oka.HolGerm.value (MvPowerSeries.constantCoeff (expandAt z r s)) := by
  change (space U r).germValue (up r z).val
    (germAt (space U r) (up r z).property s) = _
  rw [germ_value,germSeries_germ]

theorem constant_read (s : Series V r) (z : V) :
    MvPowerSeries.constantCoeff (pointSeries r z s) =
      readSection V z (MvPowerSeries.constantCoeff s) := rfl

theorem value (s : Series V r) (z : V) :
    (space U r).value (up r z) (sections V r s) =
      (MvPowerSeries.constantCoeff s).val z := by
  rw [section_value,expand_sections,constant_read,readSection_value]

theorem germ_unit (s : Series V r) (z : V) :
    IsUnit (germAt (space U r) (up r z).property (sections V r s)) ↔
      (MvPowerSeries.constantCoeff s).val z ≠ 0 := by
  rw [← value]
  change IsUnit _ ↔ (space U r).germValue (up r z).val
    (germAt (space U r) (up r z).property (sections V r s)) ≠ 0
  rw [ne_eq,LocRingSpC.germValue_eq_zero]
  exact not_not.symm

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
