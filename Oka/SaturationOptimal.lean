module

public import Oka.SaturationBound

/-! One interpolating section simultaneously detects all inclusions in an increasing sequence of saturated modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E Z : Set Y} {p y : Y} {U V W : Opens Y}
variable (P Q : Submodule (Coeff S ⊤) (Sec M ⊤)) (K L : M.Submodule)
variable (s : Sec M ⊤) (F : ℕ → Submodule (Coeff S ⊤) (Sec M ⊤)) (m : Monotone F)
variable (b : Atlas B) (hM : Coherent S M)
variable (u : P ≤ saturate (⨆ n, F n))

include D c m b hM u

theorem local_witness (p : Y) :
    ∃ t ∈ P, ∃ k : ℕ, ∀ s : Sec M ⊤,
      atPoint c M p s - atPoint c M p t ∈ power D c M p k → ∀ n,
        Occurs c s F p n → firstIndex D c P F m b hM u p ≤ n := by
  let i := firstIndex D c P F m b hM u p
  by_cases h : i = 0
  · exact ⟨0,P.zero_mem,0,fun _ _ n _ => h.le.trans (Nat.zero_le n)⟩
  have ha : ∃ t ∈ P, atPoint c M p t ∉ localSpan c (F (i-1)) p := by
    let _ := structureAt c M p
    by_contra! all
    have ht : i ≤ i-1 := by
      apply (firstIndex_le D c P F m b hM u p _).mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      exact all t.val t.property
    omega
  obtain ⟨t,ht,k⟩ := ha
  obtain ⟨n,r⟩ := jet_order D c (F (i-1)) b hM t p
  refine ⟨t,ht,n,fun s hs l hl => ?_⟩
  change i ≤ l
  by_contra! lt
  exact k (r s hs (local_mono c (m (show l ≤ i-1 by omega)) p hl))

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (H : IsStein B)
include H

theorem optimal :
    ∃ s ∈ saturate P, ∀ n, s ∈ saturate (F n) ↔ saturate P ≤ saturate (F n) := by
  obtain ⟨E,d,e⟩ := Nullstellensatz.detecting_set _ (bound_upper D c P F m b hM u)
  choose t ht k hk using fun y : E => local_witness D c P F m b hM u y.val
  obtain ⟨s,hs,r⟩ := prescribe D c P b H hM d k t ht
  refine ⟨s,hs,fun n => ⟨fun g => (compare D c P (F n) b hM).mpr ?_,fun l => l hs⟩⟩
  have h : ∀ y, firstIndex D c P F m b hM u y ≤ n :=
    (e n).mp fun y => hk y s (r y) n ((mem D c _ b hM s).mp g y.val)
  exact fun y => (firstIndex_le D c P F m b hM u y n).mp (h y)
end Oka.Grauert.Saturation
