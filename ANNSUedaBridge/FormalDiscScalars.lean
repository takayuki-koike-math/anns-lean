module

public import ANNSUedaBridge.FormalDiscGlobal
public import ANNSUedaBridge.FormalDiscTaylor

/-! # ANNS IV.2.10. The coordinates, the scalar field and evaluation on the formal point -/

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
namespace FormalDisc

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

namespace Point
variable (r : ℕ)

def fromAmbient : Ringed.Sections (ambient r).space ⊤ →+*
    Ringed.Sections (space r).space ⊤ :=
  Model.restrictAnalytic (equations r) (equations r).support ⊤

theorem fromAmbient_eq (f : Ringed.Sections (ambient r).space ⊤) :
    global r (fromAmbient r f) =
      (origin (Fin r)).expansion (analytic r
        (germAt (ambient r) (U:=⊤) (x:=(0 : Fin r → ℂ)) trivial f)) := by
  let a := germAt (ambient r) (U:=⊤) (x:=(center r).val) trivial f
  have g : globalGerm r (fromAmbient r f) = Model.entry (equations r) (center r) a :=
    (Model.entry_germ (equations r) (center r) (B:=⊤) trivial f).symm
  change stalk r (globalGerm r _) = _
  rw [g]
  exact (convergentCompletion r).injective ((through_stalk r a).trans
    ((origin (Fin r)).series_expansion (analytic r a)).symm)

theorem global_coordinate (i : Fin r) :
    global r (fromAmbient r (variableSection r i)) = MvPowerSeries.X i := by
  rw [fromAmbient_eq,analytic_coordinate]
  exact (origin (Fin r)).expansion_w i

theorem analytic_scalar (a : ℂ) :
    analytic r (germAt (ambient r) (U:=⊤) (x:=(0 : Fin r → ℂ)) trivial
      ((ambient r).scalar a)) = constants (Fin r) a :=
  EuclideanGerm.equivalence_germ (A:=Atlas.plain r) (fun _ => Iff.rfl)
    (D:=⊤) trivial ((ambient r).scalar a) (fun _ => a) analyticAt_const (fun _ => rfl)

theorem global_scalar (a : ℂ) :
    global r ((space r).scalar a) = MvPowerSeries.C a := by
  change global r (fromAmbient r ((ambient r).scalar a)) = _
  rw [fromAmbient_eq,analytic_scalar]
  exact (origin (Fin r)).expansion_incl a

theorem value (s : Ringed.Sections (space r).space ⊤) :
    MvPowerSeries.constantCoeff (global r s) =
      (space r).value (U:=⊤) ⟨center r,trivial⟩ s := by
  let a := (space r).germValue (center r) (globalGerm r s)
  have h := (vanishes r (globalGerm r (s - (space r).scalar a))).mp (by
    rw [map_sub,map_sub]
    exact sub_eq_zero.mpr (LocalCoordinates.scalar_value (space r) (center r) a).symm)
  change MvPowerSeries.constantCoeff (global r (s - (space r).scalar a)) = 0 at h
  rw [map_sub,global_scalar,map_sub,MvPowerSeries.constantCoeff_C,sub_eq_zero] at h
  exact h

end Point

end FormalDisc
end
end ANNS.ChapterIV.JetTopology
