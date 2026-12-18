module

public import Oka.Primitive

/-! A finite algebra inside a total quotient ring. No irreducibility or field hypothesis. -/

@[expose] public section
noncomputable section
open Set Polynomial
open scoped Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
local notation "K" => FractionRing R
local notation "i" => algebraMap R A
local notation "j" => algebraMap R (FractionRing R)

theorem fraction_embedding (hi : Function.Injective (algebraMap R A))
    (hn : ∀ {r}, r ∈ nonZeroDivisors R → i r ∈ nonZeroDivisors A)
    (hd : ∃ r : R, r ∈ nonZeroDivisors R ∧ ∀ u : A, ∃ v : R, u * i r = i v) :
    ∃ e : A →ₐ[R] K, Function.Injective e := by
  obtain ⟨d,hd,h⟩ := hd
  let s : nonZeroDivisors R := ⟨d,hd⟩
  have hu : IsUnit (j d) := IsLocalization.map_units K s
  choose N hN using h
  let e := fun u => IsLocalization.mk' K (N u) s
  have he (u) : e u * j d = j (N u) := IsLocalization.mk'_spec _ _ _
  have heq (x y : A) : N x = N y ↔ x = y := by
    refine ⟨fun hxy => ?_,congrArg N⟩
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff_right.mp (hn hd))
    rw [sub_mul,hN,hN,hxy,sub_self]
  have comm (r) : e (i r) = j r := by
    apply hu.mul_left_inj.mp
    rw [he,← map_mul]
    exact congrArg j (hi (by rw [map_mul,hN]))
  have ha (x y) : e (x+y) = e x + e y := by
    apply hu.mul_left_inj.mp
    rw [add_mul,he,he,he,← map_add]
    exact congrArg j (hi (by rw [map_add,← hN,← hN,← hN,add_mul]))
  have hm (x y) : e (x*y) = e x * e y := by
    apply hu.mul_left_inj.mp
    apply hu.mul_left_inj.mp
    rw [he,show e x * e y * j d * j d = e x * j d * (e y * j d) by ring,he,he,← map_mul,← map_mul]
    exact congrArg j (hi (by simp only [map_mul,← hN]; ring))
  refine ⟨{ toFun := e
            map_zero' := by simpa using comm 0
            map_one' := by simpa using comm 1
            map_add' := ha
            map_mul' := hm
            commutes' := comm },?_⟩
  intro x y hxy
  change e x = e y at hxy
  apply (heq x y).mp
  apply IsFractionRing.injective R K
  rw [← he,← he,hxy]

theorem fraction_normalization [Module.Finite R A] (e : A →ₐ[R] K) (he : Function.Injective e)
    (hs : ∀ x : K, IsIntegral R x → ∀ (a b : R), b ∈ nonZeroDivisors R →
      x * j b = j a → ∃ u : A, u * i b = i a) :
    Nonempty (A ≃ₐ[R] integralClosure R K) := by
  let f := e.codRestrict (integralClosure R K) fun u =>
    (mem_integralClosure_iff _ _).mpr ((IsIntegral.of_finite R u).map e)
  refine ⟨AlgEquiv.ofBijective f ⟨fun _ _ h => he (congrArg Subtype.val h),?_⟩⟩
  intro x
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj (nonZeroDivisors R) x.val
  obtain ⟨u,hu⟩ := hs x.val ((mem_integralClosure_iff _ _).mp x.property) _ _ b.property h
  refine ⟨u,Subtype.ext ?_⟩
  change e u = x.val
  apply (IsLocalization.map_units K b).mul_left_inj.mp
  exact (by rw [← e.commutes,← map_mul,hu,e.commutes,e.commutes]; exact h.symm)

theorem clear_integral {x : K} (hx : IsIntegral R x) {a b : R} (he : x * j b = j a) :
    ∃ P : R[X], P.Monic ∧
      ∑ k : Fin (P.natDegree+1), P.coeff k.val * a ^ k.val * b ^ (P.natDegree-k.val) = 0 := by
  obtain ⟨P,hP,hx⟩ := hx
  refine ⟨P,hP,IsFractionRing.injective R K ?_⟩
  rw [eval₂_eq_sum_range,← Fin.sum_univ_eq_sum_range _] at hx
  rw [map_sum,map_zero,← zero_mul (j b ^ P.natDegree),← hx,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul,map_mul,map_pow,map_pow,← he,mul_pow,mul_assoc,mul_assoc,← pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt),mul_assoc]

end Oka.Third
