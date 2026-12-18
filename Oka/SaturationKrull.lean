module

public import Oka.SaturationDenominator

/-! A single jet detects nonmembership in any prescribed submodule of a finite module over a Noetherian local ring. -/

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
variable {M N : SheafOfModules.{0} S} {E F Z : Set Y} {p y : Y} {U V W : Opens Y}
variable (P Q : Submodule (Coeff S ⊤) (Sec M ⊤)) (K L : M.Submodule)
variable (b : Atlas B)

theorem detect {R A : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [AddCommGroup A] [Module R A] [Module.Finite R A] (m : Ideal R) (h : m ≠ ⊤)
    (L : Submodule R A) (x : A) :
    ∃ n : ℕ, ∀ z : A, z - x ∈ m ^ n • (⊤ : Submodule R A) → z ∈ L → x ∈ L := by
  by_cases e : x ∈ L
  · exact ⟨0,fun _ _ _ => e⟩
  have t : ∃ n : ℕ, L.mkQ x ∉ m ^ n • (⊤ : Submodule R (A ⧸ L)) := by
    by_contra! k
    apply e
    apply (Submodule.Quotient.mk_eq_zero L).mp
    change L.mkQ x ∈ (⊥ : Submodule R (A ⧸ L))
    rw [← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing m h,Submodule.mem_iInf]
    exact k
  obtain ⟨n,hn⟩ := t
  refine ⟨n,fun z hz hL => False.elim (hn ?_)⟩
  have ha : L.mkQ (z-x) ∈ m ^ n • (⊤ : Submodule R (A ⧸ L)) := by
    refine Submodule.smul_induction_on
      (p := fun y => L.mkQ y ∈ m ^ n • (⊤ : Submodule R (A ⧸ L))) hz ?_ ?_
    · intro a ha v _
      rw [map_smul]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    · intro a b l r
      rw [map_add]
      exact Submodule.add_mem _ l r
  rw [map_sub,show L.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero L).mpr hL,
    zero_sub,Submodule.neg_mem_iff] at ha
  exact ha

include b in
theorem jet_order (hM : Coherent S M) (s : Sec M ⊤) (p : Y) :
    ∃ n : ℕ, ∀ z : Sec M ⊤,
      atPoint c M p z - atPoint c M p s ∈ power D c M p n →
      atPoint c M p z ∈ localSpan c P p → atPoint c M p s ∈ localSpan c P p := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.isLocal D b p
  let _ := structureAt c M p
  have := StalkRing.noetherian D b p
  have := StalkModule.finite c M p hM.1
  obtain ⟨n,e⟩ := detect (maximal D p) (maximal_ne_top p D b)
    (localSpan c P p) (atPoint c M p s)
  exact ⟨n,fun z => e (atPoint c M p z)⟩
end Oka.Grauert.Saturation
