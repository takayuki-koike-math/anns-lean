module

public import ANNSUedaBridge.FormalSectionJets

/-! # ANNS IV.6.15, arbitrary dimension. Returning from a refinement to the original trivializations -/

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

namespace Refinement
variable {D : K → Opens X} {j : K → I} {a : K → X → ℂ}
  (e : ∀ i,D i ≤ P.U (j i))
  (h : ∀ i x, x ∈ D i → L.Good (a i) x ∧ a i x ≠ 0)
  (r : ∀ i k x,x ∈ D i → x ∈ D k → P.g (j i) (j k) x * a k x = a i x)

def express (P : Transition L I) (D : K → Opens X) (j : K → I) (a : K → X → ℂ)
    (i : I) (x : X) : ℂ :=
  if u : ∃ k,x ∈ D k then P.g i (j u.choose) x * a u.choose x else 0

include e r in
theorem formula (i : I) (k : K) (hx : x ∈ P.U i) (hk : x ∈ D k) :
    express P D j a i x = P.g i (j k) x * a k x := by
  have v : ∃ k,x ∈ D k := ⟨k,hk⟩
  rw [express,dite_eq_left v]
  exact (congrArg (P.g i (j v.choose) x * ·)
    (r v.choose k x v.choose_spec hk).symm).trans (by
      rw [← mul_assoc,P.law i _ _ _ hx (e _ v.choose_spec) (e _ hk)])

include e r h in
theorem valid (i : I) (hx : x ∈ P.U i) (hv : x ∈ iSup D) :
    L.Good (express P D j a i) x ∧ express P D j a i x ≠ 0 := by
  obtain ⟨k,hk⟩ := Opens.mem_iSup.mp hv
  refine ⟨(good_mul (P.hol i _ _ hx (e _ hk)) (h k _ hk).1).congr ?_,?_⟩
  · filter_upwards [(P.U i).isOpen.mem_nhds hx,(D k).isOpen.mem_nhds hk] with y hi hy
    exact (formula e r i k hi hy).symm
  rw [formula e r i k hx hk]
  exact mul_ne_zero (P.ne i _ _ hx (e _ hk)) (h k _ hk).2

end Refinement
end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
