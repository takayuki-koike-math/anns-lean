module

public import Oka.GlobalZerosPull

/-! A power of a nonzero vanishing germ times a unit has at least the specified local nilpotence index. Zero divisors are allowed. -/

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

def single (f : Coeff S ⊤) (_ : Unit) := f

theorem member_iff (f g : Coeff S ⊤) :
    g ∈ ideal (single f) ↔ ∃ a : Coeff S ⊤, g = a * f := by
  rw [Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a,e⟩
    exact ⟨a (),by simpa [single] using e.symm⟩
  rintro ⟨a,rfl⟩
  exact ⟨fun _ => a,by simp [single]⟩

theorem ideal_single (f : Coeff S ⊤) (p : Y) :
    idealAt (single f) p = Ideal.span {global S p f} := by
  unfold idealAt generated single
  rw [range_const]

theorem principal_index (b : Atlas B) (f : B.Global) {x u : stalk B.R p}
    (hx : x ∈ maximal (unthick B) p) (h : x ≠ 0) (hu : IsUnit u) (n : ℕ)
    (e : global B.R p f = x ^ (n+1) * u) :
    n < index (unthick B) b (single f) p := by
  let D := unthick B
  let _ := StalkRing.ring D p
  have r : x ∈ radicalAt D (single f) p := by
    apply Ideal.mem_radical_iff.mpr
    refine ⟨n+1,?_⟩
    rw [ideal_single,e]
    exact (Ideal.unit_mul_mem_iff_mem _ hu).mp
      (by rw [mul_comm]; exact Ideal.subset_span rfl)
  by_contra! hn
  have a := (test_power D b (single f) p _).mp hn x r
  rw [ideal_single,Ideal.mem_span_singleton,e,pow_succ] at a
  obtain ⟨v,hv⟩ := a
  have unit : IsUnit (1 - x * u * v) := by
    rw [StalkRing.unit_iff D b,map_sub,map_one,map_mul,map_mul,
      show StalkRing.eval D p x = 0 from hx,zero_mul,zero_mul,sub_zero]
    exact one_ne_zero
  apply h
  apply reduced_pow (n := n)
  apply (Ideal.mem_bot (R := stalk B.R p)).mp
  apply (Ideal.unit_mul_mem_iff_mem _ unit).mp
  rw [mul_comm,mul_sub,mul_one,← mul_assoc,← mul_assoc,← hv,sub_self]
  exact Ideal.zero_mem _
end Oka.Grauert.GlobalZeros
