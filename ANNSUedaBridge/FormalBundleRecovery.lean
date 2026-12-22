module

public import ANNSUedaBridge.FormalBundleAgreement

/-! # ANNS IV.6.15, arbitrary dimension. An analytic frame of the original sheaf from the cocycle -/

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

/-- A single frame on the union, interpreted on the over site of the
original ringed space. -/
def frame (s : S ≤ iSup (fun i => inside W (D i))) : Frame M S :=
  Scale.frame (P:=fun i => inside W (D i)) (V:=fun i => chart b (j i))
    (fun i => b.frame (j i)) (refine_le b j e)
    (fun i _ t => unit h i t) (fun i _ _ k u => unit_res h i k u)
    (fun i k _ p q => scalar_match h b j e r i k p q) s

def TrivialNear (M : Sheaf L W) (Z : Set X) : Prop :=
  ∃ S : Opens W, Z ⊆ spread S ∧ Nonempty (Frame M S)

theorem trivial_of_transition (v : (transition b).TrivialNear Z) : TrivialNear M Z := by
  obtain ⟨K,D,j,a,c,e,h,r⟩ := v
  refine ⟨⨆ i, inside W (D i),?_,⟨frame h b j e r le_rfl⟩⟩
  intro x hx
  obtain ⟨i,hi⟩ := c x hx
  let y : W := ⟨x,spread_le (V:=chart b (j i)) (e i hi)⟩
  exact (spread_iff y).mpr (Opens.mem_iSup.mpr ⟨i,hi⟩)

end Bundle
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
