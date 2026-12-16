module

public import ANNS.ChapterIII.DistinguishedPolynomial

/-! # ANNS III.1.29. Weierstrass preparation with exact degree and uniqueness -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Weierstrass
open Filter Polynomial
open scoped Topology Classical
open Oka (HolGerm germAt)
open Oka.HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {N : ℕ} {P Q : Polynomial (HolGerm V)} {f g : HolGerm (V × ℂ)}

theorem axis_mul (f g : HolGerm (V × ℂ)) :
    axis (f * g) =ᶠ[𝓝 0] fun w ↦ axis f w * axis g w := by
  apply axis_congr (F := fun z ↦ f.representative z * g.representative z)
  exact congrArg₂ (· * ·) f.representative_germ g.representative_germ

theorem axis_polynomial (P : Polynomial (HolGerm V)) :
    axis (polynomial P) =ᶠ[𝓝 0] fun w ↦ (P.map value).eval w := by
  have h := degree_le_natDegree (p := P) |>.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  exact (axis_congr (F := polynomialFunction P _) (congrArg Subtype.val
    (polynomialFunction_germ P _ h))).trans
    (Eventually.of_forall (polynomialFunction_center P _ h))

theorem value_polynomial (P : Polynomial (HolGerm V)) :
    value (polynomial P) = value (P.coeff 0) := by
  have e : axis (polynomial P) 0 = value (polynomial P) :=
    congrArg Germ.value (polynomial P).representative_germ
  rw [← e,(axis_polynomial P).eq_of_nhds,← coeff_zero_eq_eval_zero,coeff_map]

theorem Regular.unique {M : ℕ} (h : Regular f N) (k : Regular f M) : N = M :=
  Nat.cast_injective (R := ℕ∞) (Eq.trans (Eq.symm h) k)

theorem regular_of_factor (h : Distinguished P N) (hu : IsUnit g) :
    Regular (g * polynomial P) N := by
  apply (axis_analytic _).analyticOrderAt_eq_natCast.mpr
  have he : axis g 0 = value g := congrArg Germ.value g.representative_germ
  refine ⟨axis g,axis_analytic g,he.symm ▸ ?_,?_⟩
  · exact (isUnit_iff_value_ne_zero g).mp hu
  · filter_upwards [axis_mul g (polynomial P),axis_polynomial P] with w hw hp
    rw [hw,hp,h.2.2,eval_pow,eval_X,sub_zero,smul_eq_mul,mul_comm]

theorem Distinguished.ne_zero (h : Distinguished P N) : polynomial P ≠ 0 :=
  mt (polynomial_eq_zero_iff P).mp h.monic.ne_zero

variable [FiniteDimensional ℂ V]

theorem Distinguished.dvd_iff (h : Distinguished P N) (Q : Polynomial (HolGerm V)) :
    polynomial P ∣ polynomial Q ↔ P ∣ Q :=
  distinguished_dvd_iff P Q h.monic h.center

theorem preparation_unique {M : ℕ} (hp : Distinguished P N) (hq : Distinguished Q M)
    {u v : HolGerm (V × ℂ)} (hu : IsUnit u) (hv : IsUnit v)
    (e : u * polynomial P = v * polynomial Q) : u = v ∧ P = Q := by
  have h1 : P ∣ Q := (hp.dvd_iff _).mp <| (hv.dvd_mul_left).mp (e ▸ dvd_mul_left _ _)
  have h2 : Q ∣ P := (hq.dvd_iff _).mp <| (hu.dvd_mul_left).mp (e.symm ▸ dvd_mul_left _ _)
  have e' := eq_of_monic_of_associated hp.monic hq.monic (associated_of_dvd_dvd h1 h2)
  subst Q
  exact ⟨mul_right_cancel₀ hp.ne_zero e,rfl⟩

/-- The unit and polynomial are jointly unique. This includes the case N = 0. -/
theorem theorem_1_29 (h : Regular f N) :
    ∃! d : HolGerm (V × ℂ) × Polynomial (HolGerm V),
      IsUnit d.1 ∧ Distinguished d.2 N ∧ f = d.1 * polynomial d.2 := by
  obtain ⟨p,u,hp,hc,hu,he⟩ :=
    prepared_polynomial_factor f.representative f.representative_analytic h.nonvanishing
  have e : f = u * polynomial p :=
    (show ofFun _ f.representative_analytic = f from Subtype.ext f.representative_germ).symm.trans he
  have hd : Distinguished p p.natDegree := ⟨hp,rfl,hc⟩
  have hn := Regular.unique (e ▸ h : Regular (u * polynomial p) N) (regular_of_factor hd hu)
  subst N
  refine ⟨(u,p),⟨hu,hd,e⟩,?_⟩
  rintro ⟨v,q⟩ ⟨hv,hq,ev⟩
  exact Prod.ext_iff.mpr (preparation_unique hq hd hv hu (ev.symm.trans e))

end ANNS.ChapterIII.Weierstrass
