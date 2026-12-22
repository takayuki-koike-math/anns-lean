module

public import ANNSUedaBridge.FormalBundleCharts

/-! # ANNS IV.6.15, arbitrary dimension. From local module frames to a holomorphic cocycle -/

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

variable (b : Framing M)


def transition : Transition L b.I where
  U i := spread (chart b i)
  g i j := showSec (coeff b i j)
  hol i j _ a c := showSec_good _ (overlap b i j a c)
  ne i j x a c := by
    let z : W := ⟨x,spread_le a⟩
    let T : Opens W := chart b i ⊓ chart b j
    let y : T := ⟨z,(spread_iff z).mp (overlap b i j a c)⟩
    have u : T ≤ chart b i := inf_le_left
    have v : T ≤ chart b j := inf_le_right
    change showSec (coeff b i j) y.val.val ≠ 0
    rw [coeff_pt b i j u v y]
    intro e
    have p := congrArg (pt L y) (Frame.coeff_inv (b.frame i) (b.frame j) u v)
    rw [map_mul,e,zero_mul,map_one] at p
    exact zero_ne_one p
  law i j k x a c d := by
    let z : W := ⟨x,spread_le a⟩
    let T := chart b i ⊓ chart b j ⊓ chart b k
    let y : T := ⟨z,(spread_iff z).mp (overlap b i j a c),(spread_iff z).mp d⟩
    have u : T ≤ chart b i := inf_le_left.trans inf_le_left
    have v : T ≤ chart b j := inf_le_left.trans inf_le_right
    have w : T ≤ chart b k := inf_le_right
    change showSec (coeff b i j) y.val.val * showSec (coeff b j k) y.val.val = _
    rw [coeff_pt b i j u v y,coeff_pt b j k v w y,← map_mul,
      Frame.coeff_mul (b.frame i) (b.frame j) (b.frame k) u v w]
    exact (coeff_pt b i k u w y).symm

theorem covers (c : Z ⊆ W) : (transition b).Covers Z := by
  intro x hx
  let y : W := ⟨x,c hx⟩
  obtain ⟨i,h⟩ := Opens.mem_iSup.mp (show y ∈ iSup (chart b) by
    rw [show iSup (chart b) = ⊤ from b.total]; trivial)
  exact ⟨i,(spread_iff y).mpr h⟩

end Bundle
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
