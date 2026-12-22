module

public import ANNSUedaBridge.FormalBundleUnits

/-! # ANNS IV.6.15, arbitrary dimension. Pointwise equality gives equality of the module comparisons -/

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
variable {M : Sheaf L W} {S T : Opens W}


variable {K : Type} {D : K → Opens X} {a : K → X → ℂ}
  (h : ∀ i x, x ∈ D i → L.Good (a i) x ∧ a i x ≠ 0)

variable (b : Framing M) (j : K → b.I) (e : ∀ i,D i ≤ (transition b).U (j i))
  (r : ∀ i k x,x ∈ D i → x ∈ D k → (transition b).g (j i) (j k) x * a k x = a i x)

include e in
theorem refine_le (i : K) : inside W (D i) ≤ chart b (j i) :=
  fun y hy => (spread_iff y).mp (e i hy)

include r in
theorem scalar_match (i k : K) (p : T ≤ inside W (D i)) (q : T ≤ inside W (D k)) :
    Frame.coeff (b.frame (j i)) (b.frame (j k))
      (p.trans (refine_le b j e i)) (q.trans (refine_le b j e k)) * (unit h k q).val =
        (unit h i p).val := by
  apply pt_ext (L:=L) (V:=T)
  intro y
  rw [map_mul, unit_pt h, unit_pt h, ← coeff_pt b (j i) (j k)
    (p.trans (refine_le b j e i)) (q.trans (refine_le b j e k)) y]
  exact r i k _ (p y.property) (q y.property)

end Bundle
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
