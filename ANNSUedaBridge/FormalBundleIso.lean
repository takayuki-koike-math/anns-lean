module

public import ANNSUedaBridge.FormalBundleCompare

/-! # ANNS IV.6.1–4 and IV.6.15. Shrinking the analytic neighborhood for the isomorphism -/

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

def comparison (s : S ≤ iSup (fun i => inside W (D i))) : N.over S ≅ M.over S :=
  Compare.iso (P:=fun i => inside W (D i)) (V:=fun i => chart b (j i).1)
    (W:=fun i => chart c (j i).2)
    (fun i => b.frame (j i).1) (left b c j e)
    (fun i => c.frame (j i).2) (right b c j e)
    (fun i _ t => unit h i t) (fun i _ _ k u => unit_res h i k u)
    (fun i k _ p q => match_units h b c j e r i k p q) s

def IsoNear (N M : Sheaf L W) (Z : Set X) : Prop :=
  ∃ S : Opens W, Z ⊆ spread S ∧ Nonempty (N.over S ≅ M.over S)

theorem comparison_of_trivial (v : ((transition b).difference (transition c)).TrivialNear Z) :
    IsoNear N M Z := by
  obtain ⟨K,D,j,a,t,e,h,r⟩ := v
  refine ⟨⨆ i, inside W (D i),?_,⟨comparison h b c j e r le_rfl⟩⟩
  intro x hx
  obtain ⟨i,hi⟩ := t x hx
  let y : W := ⟨x,spread_le (V:=chart b (j i).1) ((e i hi).1)⟩
  exact (spread_iff y).mpr (Opens.mem_iSup.mpr ⟨i,hi⟩)

end Bundle
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
