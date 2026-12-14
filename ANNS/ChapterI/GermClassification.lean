module

public import ANNS.ChapterI.GermConvergent
public import ANNS.ChapterI.GermValuation

/-! # ANNS I.9.2(ii) — all ideals of the quotient ring and of ℂ{w}
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Metric
open scoped Classical

namespace ANNS.HolomorphicGerm

open scoped ENat
variable {c : ℂ}

open IsDiscreteValuationRing

theorem transfer {R : Type*} [CommRing R] [IsDomain R] (e : O c ≃+* R) :
    IsDiscreteValuationRing R := by
  apply ofHasUnitMulPowIrreducibleFactorization
  refine ⟨e (w c),(MulEquiv.irreducible_iff e).mpr (w_irreducible c),?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := e.surjective x
  obtain ⟨n,u,hu⟩ := factorization (a := y) (fun he ↦ hx (by rw [he,map_zero]))
  refine ⟨n,Units.map e.toMonoidHom u,?_⟩
  rw [hu,map_mul,map_pow]
  rfl

instance convergent_dvr : IsDiscreteValuationRing ↥convergent := transfer (taylorEquiv 0)

theorem series_irreducible : Irreducible variableSeries := by
  rw [← taylorEquiv_w 0,MulEquiv.irreducible_iff]
  exact w_irreducible _

theorem unique_power {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {p : R} (hp : Irreducible p) (I : Ideal R) (hI : I ≠ ⊥) :
    ∃! n : ℕ, I = Ideal.span {p ^ n} := by
  obtain ⟨n,hn⟩ := ideal_eq_span_pow_irreducible hI hp
  refine ⟨n,hn,?_⟩
  intro m hm
  have he : (idealOrderIsoENat R).symm m = (idealOrderIsoENat R).symm n := by
    rw [idealOrderIsoENat_symm_apply_coe,idealOrderIsoENat_symm_apply_coe,
      hp.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.span_singleton_pow,← hn,← hm]
  have hh : (m : ℕ∞) = n := (idealOrderIsoENat R).symm.injective he
  exact_mod_cast hh

theorem series_ideals (I : Ideal ↥convergent) (hI : I ≠ ⊥) :
    ∃! n : ℕ, I = Ideal.span {variableSeries ^ n} :=
  unique_power series_irreducible I hI

variable {U : Set ℂ} (h : U ∈ 𝓝 c)

instance stalk_domain : IsDomain (Stalk h) :=
  Function.Injective.isDomain (stalkEquiv h) (stalkEquiv h).injective

instance stalk_dvr : IsDiscreteValuationRing (Stalk h) := transfer (stalkEquiv h).symm

theorem mini_exercise_9_2_ii (ho : IsOpen U) (hc : c ∈ U) (I : Ideal (Stalk h)) :
    I = ⊥ ∨ ∃! n : ℕ, I = Ideal.span {mk h (coordinateSection ho hc) ^ n} := by
  by_cases he : I = ⊥
  · exact Or.inl he
  apply Or.inr
  refine unique_power ?_ I he
  rw [← variable_to_coordinate h ho hc,MulEquiv.irreducible_iff]
  exact series_irreducible

end ANNS.HolomorphicGerm
