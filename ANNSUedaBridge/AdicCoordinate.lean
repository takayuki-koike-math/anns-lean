module

public import ANNSUedaBridge.AdicMarkedIdeal
public import ANNSUedaBridge.AdicUnitLifts

/-! # ANNS IV.2.22–24. Both completions and all their numbered quotients in the same coordinate -/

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

open scoped Classical
namespace AnalyticLine
open FormalPrinciple.Change.Tower ANNS.HolomorphicGerm PowerSeries

abbrev powerRing (n : ℕ) : Type := Series ⧸ Ideal.span {(X : Series)^n}

def axisPosition (n : ℕ) : Jet axis n ≃+* powerRing (n+1) :=
  Ideal.quotEquivOfEq (Ideal.span_singleton_pow _ _)

def specified (c : ℂ) (k n : ℕ) :
    Jet (marked c k) n ≃+* powerRing ((k+1)*(n+1)) :=
  (finite c k n).trans (Ideal.quotEquivOfEq (by
    rw [index_succ,axis,Ideal.span_singleton_pow]))

def intrinsicJet (n : ℕ) : Jet (IsLocalRing.maximalIdeal Series) n ≃+* powerRing (n+1) :=
  Ideal.quotEquivOfEq (by rw [intrinsic,axis,Ideal.span_singleton_pow])

theorem inequivalent (c : ℂ) (k n : ℕ) (h : 0 < k) :
    ¬ Nonempty (Jet (marked c k) n ≃+* Jet (IsLocalRing.maximalIdeal Series) n) := by
  rw [intrinsic]
  rintro ⟨e⟩
  have b : 0 < k * (n+1) := Nat.mul_pos h (Nat.succ_pos n)
  apply distinguish (n:=n) (m:=index k n) (by rw [index];omega)
  exact ⟨(finite c k n).symm.trans e⟩

def sameSeries (c : ℂ) : Limit (vanishing c ^ 2) ≃+* Limit (vanishing c) :=
  powerEquiv (vanishing c) 1

theorem preserved (c : ℂ) (a : O c) :
    sameSeries c (of (vanishing c ^ 2) a) = of (vanishing c) a :=
  power_of (vanishing c) 1 a

theorem example_2_24 (c : ℂ) :
    Nonempty (Jet (vanishing c) 0 ≃+* ℂ) ∧
    (∀ n, ¬ Nonempty (Jet (vanishing c ^ 2) n ≃+* Jet (vanishing c) n)) ∧
    Nonempty (Limit (vanishing c) ≃+* Series) ∧
    Nonempty (Limit (vanishing c ^ 2) ≃+* Series) ∧
    (vanishing c).map (taylor c) = axis ∧
    (vanishing c ^ 2).map (taylor c) = axis ^ 2 ∧
    IsLocalRing.maximalIdeal Series = axis := by
  refine ⟨⟨reduced_zeroth c⟩,different_stages c,⟨series c⟩,⟨completed c 1⟩,?_,extended c 1,intrinsic⟩
  rw [vanishing,Ideal.map_span,Set.image_singleton,taylor_w]

end AnalyticLine
end
end ANNS.ChapterIV.JetTopology
