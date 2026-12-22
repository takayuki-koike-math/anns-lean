module

public import ANNSUedaBridge.FormalAnalyticUnits

/-! # ANNS IV.6.15, arbitrary dimension. Descent of the nowhere-zero analytic section -/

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

variable {I K : Type} {J : DefiningIdeal L.object}

namespace Transition
variable {P : Transition L I}

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
variable {F : Completed P J} {S : Normalization (F.frame 0) K} {W : Opens X}

namespace Window
variable (S : Normalization (F.frame 0) K) (n : ℕ) (W : Opens X)

variable (b : Potential S n W) (hb : d (O (surface L W)) (patches S n W) 0 b = edges S n W)

include hb in
theorem frame_relation (i j : Window S n W) (hi : x ∈ spread i.B) (hj : x ∈ spread j.B) :
    P.g (S.idx i.idx) (S.idx j.idx) x * frame S n W b j x = frame S n W b i x := by
  have e := ((S.rep i.idx).exp_log (S.rep j.idx) (contained S n W i hi)
    (contained S n W j hj)).symm
  change (S.rep i.idx).ratio (S.rep j.idx) x = Complex.exp (S.edge _ _ x) at e
  rw [Lift.ratio_at,scalar_difference S n W b hb i j hi hj,Complex.exp_sub,
    div_eq_div_iff ((S.rep i.idx).ne _ (contained S n W i hi)) (Complex.exp_ne_zero _)] at e
  rw [frame,frame,Pi.div_apply,Pi.div_apply,Function.comp_apply,Function.comp_apply,
    ← mul_div_assoc,div_eq_div_iff (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)]
  exact e.trans (mul_comm _ _)

include hb in
theorem trivial (w : W ≤ S.region) (cw : J.support ⊆ (W : Set X)) :
    P.TrivialNear J.support := by
  refine ⟨Window S n W,fun i => spread i.B,fun i => S.idx i.idx,frame S n W b,
    fun x hx => ?_,fun i => (contained S n W i).trans (S.rep i.idx).le,
    fun i _ hi => frame_hol S n W b i hi,fun i j _ => frame_relation S n W b hb i j⟩
  let y : W := ⟨x,cw hx⟩
  have a : y ∈ iSup (B : Window S n W → Opens W) := by rw [total w n]; trivial
  obtain ⟨i,k⟩ := Opens.mem_iSup.mp a
  exact ⟨i,(spread_iff y).mpr k⟩

end Window
end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
