module

public import ANNSUedaBridge.FormalIVStalkFormula
public import ANNSUedaBridge.FormalIVGermFlat
public import ANNSUedaBridge.FormalIVDescent

/-! # ANNS IV.2.14–15. Flatness and faithful descent at a singleton -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic

namespace Basis
variable (P : Basis R) (h : IsFormal R)

/-- Flatness at every point of the interior, including non-reduced stages. -/
theorem flat_inside (hx : x ∈ interior K) (hk : P.good K)
    (r : ∀ {L : Set R.space}, P.good L → ∀ j : L ⊆ K, (cut j).Flat) :
    (atPoint h hx).Flat := by
  let i : P.Index x := ⟨K,hk,hx⟩
  apply (P.germs h x).to_germ i
  intro j le
  exact r j.good ((P.index_le i j).mp le)

/-- The canonical map from the germ ring to the orderwise sections over the singleton. -/
def point (x : R.space) : LocalRing R x →+* B R {x} :=
  (Ring.DirectLimit.lift (P.Rings x) (P.diagram x).maps (B R {x})
    (fun i => cut (singleton_subset_iff.mpr (interior_subset i.contains)))
    (fun _ _ _ _ => rfl)).comp (P.stalkEquiv h x).symm.toRingHom

theorem point_comp (i : P.Index x) (s : B R i.carrier) :
    P.point h x (atPoint h i.contains s) =
      cut (singleton_subset_iff.mpr (interior_subset i.contains)) s := by
  have e : (P.stalkEquiv h x).symm.toRingHom (atPoint h i.contains s) =
      Ring.DirectLimit.of (P.Rings x) (P.diagram x).maps i s :=
    (P.stalkEquiv h x).symm_apply_eq.mpr (P.stalkEquiv_of h i s).symm
  rw [point,RingHom.comp_apply,e]
  exact Ring.DirectLimit.lift_of (B R {x})
    (fun j : P.Index x => cut (singleton_subset_iff.mpr (interior_subset j.contains)))
    (fun _ _ _ _ => rfl) i s

theorem point_flat
    (r : ∀ {L : Set R.space}, P.good L → ∀ j : ({x} : Set R.space) ⊆ L, (cut j).Flat) :
    (P.point h x).Flat := by
  apply (P.germs h x).from_germ
  intro i
  have e : (P.point h x).comp ((P.germs h x).atPoint i) =
      cut (singleton_subset_iff.mpr (interior_subset i.contains)) :=
    RingHom.ext fun s => P.point_comp h i s
  rw [e]
  exact r i.good _

theorem point_eval (a : LocalRing R x) :
    eval x (mem_singleton x) (P.point h x a) = Tower.of _ a := by
  obtain ⟨i,s,rfl⟩ := (P.germs h x).cover a
  change eval x (mem_singleton x) (P.point h x (atPoint h i.contains s)) = _
  rw [P.point_comp h i]
  have e := toCompact_toOpen h (U := insideOpen i.carrier)
    (K := i.carrier) interior_subset (L := {x})
    (singleton_subset_iff.mpr i.contains) s
  exact (congrArg (eval x (mem_singleton x)) e).symm

include h in
theorem noetherian_stalk (single : IsNoetherianRing (B R {x}))
    (r : ∀ {L : Set R.space}, P.good L → ∀ j : ({x} : Set R.space) ⊆ L, (cut j).Flat) :
    IsNoetherianRing (LocalRing R x) := by
  let p : (ideal R).base := ⟨x,(support R).ge (mem_univ _)⟩
  let v := (Tower.level ((ideal R).atPoint x) 0).comp (eval x (mem_singleton x))
  have := FormalSpace.jet_local (ideal R) p 0
  have hv : v.comp (P.point h x) = Tower.take ((ideal R).atPoint x) 0 :=
    RingHom.ext fun a => congrArg (Tower.level _ 0) (P.point_eval h a)
  have ht : IsLocalHom (v.comp (P.point h x)) := hv.symm ▸ FormalSpace.take_local (ideal R) p 0
  exact descend (P.point h x) v (P.point_flat h r)

end Basis
end Compact

end ANNS.ChapterIV.SteinLimit
