module

public import ANNSUedaBridge.FormalDiscPoint

/-! # ANNS IV.2.10. Stalk of the one-point formal complex space -/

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

def analytic : LocalRing (ambient r) (0 : Fin r → ℂ) ≃+* convergent r :=
  EuclideanGerm.equivalence (A:=Atlas.plain r) (fun _ => Iff.rfl)

theorem analytic_coordinate (i : Fin r) :
    analytic r (germAt (ambient r) (U:=⊤) (x:=(0 : Fin r → ℂ)) trivial (variableSection r i)) =
      Oka.Grauert.Coordinate.variableAt i :=
  EuclideanGerm.equivalence_germ (A:=Atlas.plain r) (fun _ => Iff.rfl)
    (D:=⊤) trivial (variableSection r i) (fun z => z i)
    (Oka.Grauert.Coordinate.analytic_coord i 0) (fun _ => rfl)

theorem map_ideal :
    ((equations r).atPoint (center r).val).map (analytic r).toRingHom = marked r := by
  change ((equations r).atPoint (0 : Fin r → ℂ)).map (analytic r).toRingHom = marked r
  rw [equations,DefiningIdeal.generated_germs,Ideal.map_span,← Set.range_comp]
  exact congrArg (fun f : Fin r → convergent r => Ideal.span (range f))
    (funext (analytic_coordinate r))

theorem dense : DenseMap ((equations r).atPoint (center r).val) (marked r)
    (analytic r).toRingHom := DenseMap.of_equiv _ (map_ideal r)

def coordinates :
    Tower.Limit ((equations r).atPoint (center r).val) ≃+* formalRing r :=
  (dense r).limitEquiv.trans (convergentCompletion r).symm

def stalk : LocalRing (space r) (center r) ≃+* formalRing r :=
  (Model.isolatedEquiv (equations r) (center_open r)).trans (coordinates r)

theorem through_stalk (a : LocalRing (ambient r) (center r).val) :
    convergentCompletion r (stalk r (Model.entry (equations r) (center r) a)) =
      Tower.of (marked r) (analytic r a) := by
  change convergentCompletion r ((convergentCompletion r).symm
    ((dense r).limitEquiv ((Model.value (equations r) (center r)).hom _))) = _
  rw [RingEquiv.apply_symm_apply,Model.value_entry]
  rfl

end Point

end FormalDisc
end
end ANNS.ChapterIV.JetTopology
