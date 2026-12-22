module

public import ANNSUedaBridge.FormalBundleTransition
public import ANNSUedaBridge.FormalOverFrame

/-! # ANNS IV.6.15, arbitrary dimension. Local frames supplied by nonzero holomorphic functions -/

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

abbrev inside (W U : Opens X) : Opens W :=
  ⟨Subtype.val ⁻¹' (U : Set X),U.isOpen.preimage continuous_subtypeVal⟩

theorem good_one : L.Good (1 : X → ℂ) x := analyticAt_const

def unit (i : K) (k : T ≤ inside W (D i)) : (Sec L T)ˣ where
  val := fromFunction (L:=L) (f:=a i) (fun y => (h i _ (k y.property)).1)
  inv := fromFunction (L:=L) (f:=1 / a i) (fun y =>
    good_div good_one (h i _ (k y.property)).1 (h i _ (k y.property)).2)
  val_inv := by
    apply pt_ext
    intro y
    rw [map_mul,fromFunction_pt,fromFunction_pt,map_one,Pi.div_apply,Pi.one_apply,
      one_div,mul_inv_cancel₀ (h i _ (k y.property)).2]
  inv_val := by
    apply pt_ext
    intro y
    rw [map_mul,fromFunction_pt,fromFunction_pt,map_one,Pi.div_apply,Pi.one_apply,
      one_div,inv_mul_cancel₀ (h i _ (k y.property)).2]

theorem unit_pt (i : K) (k : T ≤ inside W (D i)) (y : T) :
    pt L y (unit h i k).val = a i y.val.val :=
  fromFunction_pt (fun z : T => (h i _ (k z.property)).1) y

theorem unit_res (i : K) (k : T ≤ inside W (D i)) (u : S ≤ T) :
    Frame.resR (X:=Space L W) u (unit h i k).val = (unit h i (u.trans k)).val := by
  apply pt_ext (L:=L) (V:=S)
  intro y
  exact (pt_res u _ y).trans ((unit_pt h i k _).trans (unit_pt h i (u.trans k) y).symm)

end Bundle
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
