module

public import ANNSUedaBridge.FormalCylinderOpens
public import ANNSUedaBridge.AdicSplitTransfer

/-! # ANNS IV.2.10. Every normal jet at every base point -/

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

theorem normal_germ (p : Center U r) (i : Fin r) :
    localChart p.val (germAt (ambient U r) (x:=p.val) (U:=⊤) trivial
      (normalSection U r i)) = coord d r i := by
  let f : E (d+r) → ℂ := fun z => z (Fin.natAdd d i)
  have hf : AnalyticOnNhd ℂ f (ambientOpen (tube U r) ⊤) :=
    fun z _ => Oka.Grauert.Coordinate.analytic_coord _ z
  rw [chart_germ (V:=⊤) (U:=tube U r) ⟨p.val,trivial⟩]
  rw [readSection_spec _ f hf (fun _ => rfl)]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun t => ?_
  change t (Fin.natAdd d i) + p.val.val (Fin.natAdd d i) = t (Fin.natAdd d i)
  rw [(support _).mp p.property i,add_zero]

theorem chart_ideal (p : Center U r) :
    ((equations U r).atPoint p.val).map (localChart p.val).toRingHom = normal d r := by
  have eq (z : tube U r) :
      ((equations U r).atPoint z).map (localChart z).toRingHom =
        Ideal.span (range (fun i : Fin r => localChart z
          (germAt (ambient U r) (x:=z) (U:=⊤) trivial (normalSection U r i)))) := by
    rw [equations,DefiningIdeal.generated_germs,Ideal.map_span,← Set.range_comp]
    rfl
  rw [eq]
  exact congrArg (fun f : Fin r → G (d+r) => Ideal.span (range f)) (funext (normal_germ p))

theorem dense (p : Center U r) :
    DenseMap ((equations U r).atPoint p.val) (normal d r) (localChart p.val).toRingHom :=
  DenseMap.of_equiv _ (chart_ideal p)

abbrev Fiber (p : Center U r) := Model.Fiber (equations U r) p

def expand (p : Center U r) : Fiber p ≃+* PS r (G d) :=
  (dense p).limitEquiv.trans (block d r).series.symm

theorem expand_jet (p : Center U r) (t : Fiber p) (n : ℕ) :
    (block d r).truncation n (expand p t) = (dense p).jet n (level _ n t) := by
  change level _ _ ((block d r).series ((block d r).series.symm _)) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

theorem expand_order (p : Center U r) (t : Fiber p) (n : ℕ)
    (b : LocalRing (ambient U r) p.val) :
    level _ n t = Tower.take _ n b ↔
      Tower.take (normal d r) n (localChart p.val b) = (block d r).truncation n (expand p t) := by
  rw [expand_jet]
  exact ⟨fun e => (congrArg ((dense p).jet n) e).symm,fun e =>
    (dense p).jet_injective n e.symm⟩

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
