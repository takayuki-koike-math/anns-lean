module

public import Oka.NullSpread

/-! The local nilpotence index of an analytic zero scheme. It is zero off its support. The least exponent for containment of the full radical power is upper semicontinuous. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable (f : J → Coeff S ⊤)

include b
omit [Fintype J] in
theorem exists_exponent (p : Y) : ∃ n : ℕ, radicalAt D f p ^ n ≤ idealAt f p := by
  let _ := StalkRing.ring D p
  have := StalkRing.noetherian D b p
  exact Ideal.exists_pow_le_of_le_radical_of_fg (show radicalAt D f p ≤ (idealAt f p).radical from le_rfl)
    (IsNoetherian.noetherian _)

def index (p : Y) : ℕ := Nat.find (exists_exponent D b f p)

omit [Fintype J] in
theorem index_le (p : Y) (n : ℕ) :
    index D b f p ≤ n ↔ radicalAt D f p ^ n ≤ idealAt f p := by
  refine ⟨fun h => (Ideal.pow_le_pow_right h).trans ?_,Nat.find_min' (exists_exponent D b f p)⟩
  exact Nat.find_spec (exists_exponent D b f p)

omit [Fintype J] in
theorem index_zero (p : Y) :
    index D b f p = 0 ↔ p ∉ zeroSet D f := by
  let _ := StalkRing.ring D p
  rw [← Nat.le_zero,index_le,pow_zero,Ideal.one_eq_top,top_le_iff]
  refine ⟨fun h hp => ?_,away D b f p⟩
  have e : idealAt f p ≤ maximal D p := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (StalkRing.eval_global D p (f j)).trans (hp j)
  exact StalkModule.maximal_ne_top p D b (top_le_iff.mp (h.ge.trans e))

theorem upper (p : Y) : ∀ᶠ y in 𝓝 p, index D b f y ≤ index D b f p := by
  obtain ⟨U,hp,I,fi,s,hs⟩ := generating (finite D b (analytic D f)) p
  let t (j : I) : Coeff S U := (s j).val
  have h : generated t hp ^ index D b f p ≤ idealAt f p := by
    rw [show generated t hp = _ from generators D b f s hs hp]
    exact (index_le D b f p _).mp le_rfl
  filter_upwards [spread_power D f hp t _ h,U.isOpen.mem_nhds hp] with y hy h
  apply (index_le D b f y _).mpr
  rw [← generators D b f s hs h]
  exact hy h
end Oka.Grauert.Nullstellensatz
