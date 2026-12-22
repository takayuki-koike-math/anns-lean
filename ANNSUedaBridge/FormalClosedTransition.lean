module

public import ANNSUedaBridge.FormalClosedDetect

/-! # ANNS IV.2.17. Compatibility with all transition maps without choosing global lifts -/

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

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

abbrev restrict (J : DefiningIdeal R) (i : A ≤ B) : Full J B → Full J A :=
  cut (inherited J) (W:=J.pre A) (B:=J.pre B) (fun _ y => i y)

theorem trace_cut (J : DefiningIdeal R) (n : ℕ) (i : A ≤ B) (s : Full J B) :
    trace J n A (restrict J i s) = Coherence.cut (finiteModule J n) i (trace J n B s) := rfl

theorem natural (f : M ⟶ N) (i : A ≤ B) (s : Coherence.Sec M B) :
    f.val.app (op A) (Coherence.cut M i s) = Coherence.cut N i (f.val.app (op B) s) :=
  ConcreteCategory.congr_hom (f.val.naturality (homOfLE i).op) s

theorem component_cut (J : DefiningIdeal R) (n : ℕ) (i : A ≤ B) (s : Full J B) :
    component J n A (restrict J i s) = Coherence.cut (quotient J n) i (component J n B s) := by
  unfold component
  rw [trace_cut,natural]

theorem component_down (J : DefiningIdeal R) (d : m ≤ n) (s : Full J B) :
    (down J d).val.app (op B) (component J n B s) = component J m B s := by
  apply sec_ext (M:=quotient J m) (B:=B)
  intro x b
  obtain ⟨A,i,a,w,k⟩ := Oka.Transfer.epi_lifts (reduce J n) inferInstance B
    (component J n B s) x b
  have e : component J n A (expand J A w) = component J n A (restrict J i s) := by
    rw [component_expand,component_cut]
    exact k
  have v : (down J d).val.app (op A) (component J n A (expand J A w)) =
      component J m A (expand J A w) := by
    rw [component_expand,component_expand]
    exact apply_comp _ _ _ (reduce_down J d) A w
  rw [← atGerm_cut (M:=quotient J m) i a,← atGerm_cut (M:=quotient J m) i a (component J m B s)]
  apply congrArg (atGerm (quotient J m) a)
  rw [← natural,← component_cut,← component_cut,← e,v]
  exact component_lower J d e

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
