module

public import ANNSUedaBridge.FormalLineDifference
public import ANNSUedaBridge.FormalOverCompare

/-! # ANNS IV.6.1–4 and IV.6.15. Agreement for maps between two invertible modules -/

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

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

namespace Bundle
open AlgebraicGeometry Descent
variable {W : Opens X}
variable {M N : Sheaf L W} {S T : Opens W}


variable {K : Type} {D : K → Opens X} {a : K → X → ℂ}
  (h : ∀ i x, x ∈ D i → L.Good (a i) x ∧ a i x ≠ 0)

variable (b : Framing M) (c : Framing N)
  (j : K → b.I × c.I)
  (e : ∀ i,D i ≤ ((transition b).difference (transition c)).U (j i))
  (r : ∀ i k x,x ∈ D i → x ∈ D k →
    ((transition b).difference (transition c)).g (j i) (j k) x * a k x = a i x)

include e in
theorem left (i : K) : inside W (D i) ≤ chart b (j i).1 :=
  refine_le b (fun i => (j i).1) (fun i => (e i).trans inf_le_left) i

include e in
theorem right (i : K) : inside W (D i) ≤ chart c (j i).2 :=
  refine_le c (fun i => (j i).2) (fun i => (e i).trans inf_le_right) i

include r in
theorem match_units (i k : K) (p : T ≤ inside W (D i)) (q : T ≤ inside W (D k)) :
    Frame.coeff (b.frame (j i).1) (b.frame (j k).1)
      (p.trans (left b c j e i)) (q.trans (left b c j e k)) * (unit h k q).val =
        (unit h i p).val * Frame.coeff (c.frame (j i).2) (c.frame (j k).2)
          (p.trans (right b c j e i)) (q.trans (right b c j e k)) := by
  apply pt_ext (L:=L) (V:=T)
  intro y
  rw [map_mul,map_mul,unit_pt h,unit_pt h,
    ← coeff_pt b (j i).1 (j k).1 (p.trans (left b c j e i)) (q.trans (left b c j e k)) y,
    ← coeff_pt c (j i).2 (j k).2 (p.trans (right b c j e i)) (q.trans (right b c j e k)) y]
  exact (Transition.difference_formula (e i (p y.property)) (e k (q y.property))).mp
    (r i k _ (p y.property) (q y.property))

end Bundle
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
