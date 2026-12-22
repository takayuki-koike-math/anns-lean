module

public import ANNSUedaBridge.FormalCylinderSections
public import ANNS.ChapterIII.ScalarGerm

/-! # ANNS IV.2.10. Taylor expansion on germs and compatibility with complex scalars -/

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

def germSeries (p : Center U r) : LocalRing (space U r) p →+* PS r (G d) :=
  (expand p).toRingHom.comp (Model.value (equations U r) p).hom

theorem germSeries_germ (z : V) (s : Sec V r) :
    germSeries (up r z).val (germAt (space U r) (up r z).property s) =
      expandAt z r s :=
  congrArg (expand (up r z).val)
    (Model.value_germ (equations U r) (up r z).val (up r z).property s)

theorem expand_of (p : Center U r) (a : LocalRing (ambient U r) p.val) :
    expand p (Tower.of _ a) = (block d r).expansion (localChart p.val a) := by
  apply (block d r).series.injective
  rw [Block.series_expansion]
  apply Tower.ext
  intro n
  exact (expand_jet p (Tower.of _ a) n).trans ((dense p).jet_take n a)

theorem germSeries_entry (p : Center U r) (a : LocalRing (ambient U r) p.val) :
    germSeries p (Model.entry (equations U r) p a) =
      (block d r).expansion (localChart p.val a) := by
  change expand p ((Model.value _ _).hom _) = _
  rw [Model.value_entry,expand_of]

theorem chart_scalar (p : tube U r) (a : ℂ) :
    localChart p (LocalCoordinates.scalar (ambient U r) p a) = constants (Fin (d+r)) a := by
  change localChart p (germAt (ambient U r) (x:=p) (U:=⊤) trivial
    ((ambient U r).scalar a)) = _
  rw [chart_germ (U:=tube U r) (V:=⊤) ⟨p,trivial⟩]
  exact readSection_spec _ (fun _ => a) (fun _ _ => analyticAt_const) (fun _ => rfl) _

theorem germSeries_scalar (p : Center U r) (a : ℂ) :
    germSeries p (LocalCoordinates.scalar (space U r) p a) =
      MvPowerSeries.C (constants (Fin d) a) := by
  have h : LocalCoordinates.scalar (space U r) p a = Model.entry (equations U r) p
      (LocalCoordinates.scalar (ambient U r) p.val a) :=
    (Model.entry_germ (equations U r) p (B:=⊤) trivial ((ambient U r).scalar a)).symm
  rw [h,germSeries_entry,chart_scalar]
  exact (block d r).expansion_incl (constants _ a)

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
