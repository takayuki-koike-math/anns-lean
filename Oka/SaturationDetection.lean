module

public import Oka.SaturationStage

/-! A single system of finite jets detects the first global saturated stage of a section, even if there is no such stage. -/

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

variable (h : s ∈ saturate (⨆ n, F n))
include m b hM D c h

theorem local_detection (p : Y) :
    ∃ k : ℕ, ∀ t : Sec M ⊤,
      atPoint c M p t - atPoint c M p s ∈ power D c M p k →
        ∀ n, t ∈ F n → Occurs c s F p n := by
  let u := stage D c s F m b hM h p
  obtain ⟨k,r⟩ := jet_order D c (F (u-1)) b hM s p
  refine ⟨k,fun t e n ht => (stage_le D c s F m b hM h p n).mp ?_⟩
  change u ≤ n
  by_contra! lt
  have t' := r t e (element c _ (m (show n ≤ u-1 by omega) ht) p)
  have l : u ≤ u-1 := (stage_le D c s F m b hM h p _).mpr t'
  omega

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem detection :
    ∃ (E : Set Y) (_ : Remmert.Isolated E) (k : E → ℕ),
      ∀ t : Sec M ⊤, Agrees D c s t E k → ∀ n, t ∈ F n → s ∈ saturate (F n) := by
  obtain ⟨E,d,e⟩ := selection D c s F m b hM h
  choose k hk using fun y : E => local_detection D c s F m b hM h y.val
  exact ⟨E,d,k,fun t ht n hn => (e n).mp (fun y => hk y t (ht y) n hn)⟩

omit h in
theorem discrete_bound
    (u : ∀ E : Set Y, Remmert.Isolated E → Approximable D c (⨆ n, F n) s E) :
    ∃ n, s ∈ saturate (F n) := by
  have h : s ∈ saturate (⨆ n, F n) :=
    (mem D c _ b hM s).mpr (fun p => necessary D c _ s b hM
      (u _ (finite_isolated (finite_singleton p))) ⟨p,rfl⟩)
  obtain ⟨E,d,k,hk⟩ := detection D c s F m b hM h
  obtain ⟨t,ht,e⟩ := u E d k
  obtain ⟨n,hn⟩ := (Submodule.mem_iSup_of_directed _ m.directed_le).mp ht
  exact ⟨n,hk t e n hn⟩
end Oka.Grauert.Saturation
