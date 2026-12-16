module

public import Oka.FiniteStalkRows

/-! Tuples whose combinations are torsion, and a common exponent for a finite family of them. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.PowerBound
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L : Type}
variable {N : SheafOfModules.{0} B.R} {M : SheafOfModules.{0} S}
variable {D : Thickening S B} {z : Coeff S ⊤} {n : ℕ}


abbrev powAct (z : Coeff S ⊤) (n : ℕ) (s : Sec M U) :=
  ρ S (le_top (a := U)) (z^n) • s

def Holds (p : Y) (M : SheafOfModules.{0} S) (z : Coeff S ⊤) (n : ℕ) : Prop :=
  ∀ {U : Opens Y}, p ∈ U → ∀ (s : Sec M U) (m : ℕ), powAct (M := M) z m s = 0 →
    ∃ (W : Opens Y) (k : W ≤ U), p ∈ W ∧ powAct (M := M) z n (rst M k s) = 0

theorem restrict (i : V ≤ U) (s : Sec M U) :
    rst M i (powAct (M := M) z n s) = powAct (M := M) z n (rst M i s) := by
  rw [powAct,rst_smul,Transfer.rr]

theorem weaken {s : Sec M U} (h : powAct (M := M) z n s = 0) {m : ℕ} (e : n ≤ m) :
    powAct (M := M) z m s = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  unfold powAct at *
  rw [Nat.add_comm,pow_add,map_mul,mul_smul,h,smul_zero]

variable [Fintype I] [Fintype L] (s : I → Sec N U) (t : B.Global)

def combine (i : W ≤ U) (a : Row B.R I W) : Sec N W :=
  ∑ u, a u • rst N i (s u)

theorem combine_cut (i : W ≤ U) (j : V ≤ W) (a : Row B.R I W) :
    combine s (j.trans i) (cut j a) = rst N j (combine s i a) := by
  simp only [combine,cut,rst_sum,rst_smul,rst_rst]

theorem combine_mix (i : V ≤ U) (G : L → Row B.R I V)
    (j : W ≤ V) (a : Row B.R L W) :
    combine s (j.trans i) (mix G j a) =
      ∑ l, a l • rst N j (combine s i (G l)) := by
  simp only [combine,mix,rst_sum,rst_smul,rst_rst,Finset.sum_smul,Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm]

def torsion (W : Opens Y) (i : W ≤ U) (a : Row B.R I W) : Prop :=
  ∃ n, powAct (M := N) t n (combine s i a) = 0

theorem torsion_cut (i : V ≤ U) (a : Row B.R I V) (h : torsion s t V i a)
    (j : W ≤ V) : torsion s t W (j.trans i) (cut j a) := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m,by rw [combine_cut s i j,← restrict,hm,rst_zero]⟩

theorem bound_mix (i : V ≤ U) (G : L → Row B.R I V)
    (h : ∀ l, torsion s t V i (G l)) :
    ∃ n, ∀ (W : Opens Y) (j : W ≤ V) (a : Row B.R L W),
      powAct (M := N) t n (combine s (j.trans i) (mix G j a)) = 0 := by
  unfold torsion at h
  choose m hm using h
  refine ⟨Finset.univ.sup m,fun W j a => ?_⟩
  rw [combine_mix s i G j,powAct,Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro l hl
  have he := weaken (hm l) (Finset.le_sup (f := m) hl)
  have hc (a b : Coeff B.R W) : a*b = b*a := B.ext fun p => by rw [map_mul,map_mul,mul_comm]
  rw [← mul_smul,hc,mul_smul,← powAct,← restrict,he,rst_zero,smul_zero]

end Oka.Grauert.PowerBound
