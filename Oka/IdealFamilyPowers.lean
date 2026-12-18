module

public import Oka.IdealFamilyFunctions

/-! Local equations and the underlying zero set of an ideal power. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}

def product (P Q : Ideals S) : Ideals S := fun y => let _ := StalkRing.ring D y; P y * Q y

def power (P : Ideals S) (n : ℕ) : Ideals S := fun y => let _ := StalkRing.ring D y; P y ^ n

theorem Defines.product {a : I → Coeff S U} {v : J → Coeff S U}
    (h : Defines P a) (k : Defines Q v) :
    Defines (IdealFamily.product D P Q) (fun d : I × J => a d.1 * v d.2) := by
  intro y hy
  let _ := StalkRing.ring D y
  change P y * Q y = _
  rw [h y hy,k y hy,Nullstellensatz.generated,Nullstellensatz.generated,Ideal.span_mul_span]
  apply congrArg Ideal.span
  ext z
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),map_mul _ _ _⟩
  · rintro ⟨d,rfl⟩
    exact ⟨_,⟨d.1,rfl⟩,_,⟨d.2,rfl⟩,(map_mul _ _ _).symm⟩

theorem Local.mul (h : Local P) (k : Local Q) : Local (IdealFamily.product D P Q) := by
  intro p
  obtain ⟨U,hp,I,fI,a,ha⟩ := h p
  obtain ⟨V,hv,J,fJ,v,hv'⟩ := k p
  exact ⟨U ⊓ V,⟨hp,hv⟩,I × J,inferInstance,_,
    (ha.restrict (V := U ⊓ V) inf_le_left).product D (hv'.restrict inf_le_right)⟩

theorem Local.pow (h : Local P) (n : ℕ) : Local (power D P n) := by
  induction n with
  | zero =>
    intro p
    refine ⟨⊤,trivial,Unit,inferInstance,fun _ => 1,fun y hy => ?_⟩
    let _ := StalkRing.ring D y
    change P y ^ 0 = _
    rw [pow_zero,Ideal.one_eq_top]
    symm
    apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
    apply Ideal.subset_span
    exact ⟨(),map_one _⟩
  | succ n ih =>
    have e : power D P (n + 1) = IdealFamily.product D (power D P n) P := by
      funext y
      let _ := StalkRing.ring D y
      exact pow_succ (P y) n
    rw [e]
    exact ih.mul D h

theorem zeros_power (P : Ideals S) {n : ℕ} (hn : 0 < n) :
    zeros (power D P n) = zeros P := by
  ext y
  let _ := StalkRing.ring D y
  change P y ^ n ≠ ⊤ ↔ P y ≠ ⊤
  constructor
  · intro h e
    rw [e,← Ideal.one_eq_top,one_pow,Ideal.one_eq_top] at h
    exact h rfl
  · intro h e
    exact h (top_unique (e ▸ (Ideal.pow_le_self (show n ≠ 0 from hn.ne'))))
end Oka.Grauert.IdealFamily

