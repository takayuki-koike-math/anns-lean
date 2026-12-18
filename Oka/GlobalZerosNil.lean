module

public import Oka.GlobalZerosThick

/-! A locally nilpotent kernel on a Stein space is nilpotent on global sections if all its global sections are nilpotent individually. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B)
variable {J : Type} [Fintype J]

theorem powers {R : Type} [CommRing R] {I J K : Ideal R} (l : J ≤ I ⊔ K) (n : ℕ) :
    J ^ n ≤ I ⊔ K ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    exact le_sup_right
  | succ n ih =>
    rw [pow_succ,pow_succ]
    refine (Ideal.mul_mono ih l).trans ?_
    rw [Ideal.sup_mul,Ideal.mul_sup (K^n)]
    exact sup_le (Ideal.mul_le_left.trans le_sup_left)
      (sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right)

theorem single_zero : ideal (single (0 : Coeff S ⊤)) = ⊥ := by
  unfold Oka.Grauert.Nullstellensatz.ideal single
  rw [Set.range_const,Ideal.span_singleton_zero]

variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (H : IsStein B) (hs : Coherent S (SheafOfModules.unit S))
include b H hs

theorem zero_ideal (d : DiscreteTopology Y) (f : J → Coeff S ⊤) :
    vanishingIdeal D f = ideal f ⊔ RingHom.ker (D.map ⊤) := by
  let _ := Adic.ring D
  refine le_antisymm ?_ (sup_le (Ideal.le_radical.trans (radical_le D f)) ?_)
  · intro g hg
    let t (j) := D.map ⊤ (f j)
    have he : D.map ⊤ g ∈ ideal t :=
      (discrete b H d t).ge (show D.map ⊤ g ∈ vanishingIdeal (unthick B) t from hg)
    obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp he
    choose s hs' using fun j => D.map_surjective H hs (a j)
    have hx : ∑ j, s j * f j ∈ ideal f :=
      Ideal.mem_span_range_iff_exists_fun.mpr ⟨s,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,hx,_,?_,add_sub_cancel _ g⟩
    rw [RingHom.mem_ker,map_sub,sub_eq_zero,map_sum]
    simp only [map_mul,hs']
    exact ha.symm
  intro z hz y _
  simp [Parameter.value,Functions.val,RingHom.mem_ker.mp hz]

include c
theorem nil_iff : Nil D ↔ IsNilpotent (RingHom.ker (D.map ⊤)) := by
  let _ := Adic.ring D
  constructor
  · intro k
    have e : (ideal (single (0 : Coeff S ⊤))).radical =
        vanishingIdeal D (single (0 : Coeff S ⊤)) := by
      refine le_antisymm (radical_le D _) ?_
      rw [kernel_eq,single_zero]
      intro x hx
      obtain ⟨n,hn⟩ := k x hx
      exact Ideal.mem_radical_iff.mpr ⟨n,Ideal.mem_bot.mpr hn⟩
    obtain ⟨n,hn⟩ := (radical_iff_power D b _ c H hs).mp e
    rw [kernel_eq,single_zero] at hn
    exact ⟨n,bot_unique hn⟩
  rintro ⟨n,hn⟩ x hx
  have h := Ideal.pow_mem_pow (RingHom.mem_ker.mpr hx) n
  rw [hn,Ideal.zero_eq_bot,Ideal.mem_bot] at h
  exact ⟨n,h⟩
end Oka.Grauert.GlobalZeros
