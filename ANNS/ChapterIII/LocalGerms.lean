module

public import ANNS.ChapterIII.GermFactorization
public import Oka.CutHadamard
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # ANNS III.1.30–34. Local ring, maximal ideal, residue field and quotients -/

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

open Oka.Cartan Oka.Grauert.Cut

scoped instance localGerms : IsLocalRing (HolGerm V) := germ_local

theorem value_surjective : Function.Surjective (value (V := V)) :=
  fun z ↦ ⟨constGerm V z,rfl⟩

def pointEquiv (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [Subsingleton V] :
    HolGerm V ≃+* ℂ := RingEquiv.ofBijective value ⟨value_injective,value_surjective⟩

theorem mem_maximal (a : HolGerm V) :
    a ∈ IsLocalRing.maximalIdeal (HolGerm V) ↔ value a = 0 := by
  change ¬ IsUnit a ↔ _
  rw [isUnit_iff_value_ne_zero,not_ne_iff]

theorem maximal_eq_ker :
    IsLocalRing.maximalIdeal (HolGerm V) = RingHom.ker value := Ideal.ext mem_maximal

/-- Evaluation at the center identifies the residue field with the complex numbers. -/
def residueEquiv (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    IsLocalRing.ResidueField (HolGerm V) ≃+* ℂ :=
  (Ideal.quotEquivOfEq maximal_eq_ker).trans (RingHom.quotientKerEquivOfSurjective value_surjective)

theorem residueEquiv_apply (a : HolGerm V) :
    residueEquiv V (IsLocalRing.residue (HolGerm V) a) = value a := rfl

variable {ι : Type}

def coordinate (L : V ≃L[ℂ] (ι → ℂ)) (i : ι) : HolGerm V :=
  ofFun (coord L 0 i) (coord_hol L 0 i 0)

theorem coordinate_center (L : V ≃L[ℂ] (ι → ℂ)) (i : ι) :
    value (coordinate L i) = 0 := by simp [coordinate,coord]

theorem maximal_eq_coordinates [FiniteDimensional ℂ V] [Fintype ι] (L : V ≃L[ℂ] (ι → ℂ)) :
    IsLocalRing.maximalIdeal (HolGerm V) = Ideal.span (Set.range (coordinate L)) := by
  apply le_antisymm
  · intro a ha
    have h0 : a.representative 0 = 0 := (congrArg Germ.value a.representative_germ).trans
      ((mem_maximal a).mp ha)
    obtain ⟨c,hc,he⟩ := hadamard L a.representative_analytic
    have e : a = ∑ i, ofFun (c i) (hc i) * coordinate L i := by
      apply Subtype.ext
      rw [← a.representative_germ]
      change _ = (Oka.holSubring V).subtype _
      rw [map_sum]
      change _ = ∑ i, ((fun x ↦ c i x * coord L 0 i x) : Germ (𝓝 (0 : V)) ℂ)
      rw [← Germ.coe_sum]
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall (fun x ↦ by simpa only [h0,sub_zero,Finset.sum_apply] using he x)
    rw [e]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_range_self i))
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (mem_maximal _).mpr (coordinate_center L i)

theorem remark_1_34 [FiniteDimensional ℂ V] (I : Ideal (HolGerm V)) :
    IsNoetherianRing (HolGerm V ⧸ I) := by
  let _ := theorem_1_32 V
  exact isNoetherianRing_of_surjective _ _ (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- The coordinate w in one variable. -/
def w : HolGerm ℂ := ofFun id analyticAt_id

theorem w_ne_zero : w ≠ 0 := by
  intro e
  have h : (id : ℂ → ℂ) =ᶠ[𝓝 0] fun _ ↦ 0 := Germ.coe_eq.mp (congrArg Subtype.val e)
  apply powers_nonzero 1
  exact h.mono fun z hz ↦ not_not.mpr (by simpa only [pow_one,id_eq] using hz)

abbrev doublePoint := Ideal.span ({w ^ 2} : Set (HolGerm ℂ))

theorem remark_1_34_double_point :
    Ideal.Quotient.mk doublePoint w ≠ 0 ∧ Ideal.Quotient.mk doublePoint w ^ 2 = 0 := by
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem,Ne,Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨fun he ↦ ?_,Ideal.subset_span rfl⟩
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp he
  rw [pow_two,mul_assoc] at hu
  have h : IsUnit w := isUnit_of_dvd_one ⟨u,mul_left_cancel₀ w_ne_zero
    ((mul_one w).trans hu)⟩
  exact (isUnit_iff_value_ne_zero w).mp h rfl

theorem double_point_not_domain : ¬ IsDomain (HolGerm ℂ ⧸ doublePoint) := by
  intro _
  exact pow_ne_zero 2 remark_1_34_double_point.1 remark_1_34_double_point.2

end ANNS.ChapterIII.Weierstrass
