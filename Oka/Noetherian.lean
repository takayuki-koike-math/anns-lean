module

public import Oka.Induction
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-! The convergent local ring is Noetherian by preparation, division and Hilbert's basis theorem. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.HolGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem fg_image {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {I : Ideal R} (h : I.FG) : (Ideal.map f I).FG := by
  obtain ⟨s,hs,he⟩ := Submodule.fg_def.mp h
  refine Submodule.fg_def.mpr ⟨_, hs.image f, ?_⟩
  change Ideal.span s = I at he
  rw [← he,Ideal.map_span]

theorem exists_nonzero {R : Type} [CommRing R] {I : Ideal R} (h : I ≠ ⊥) :
    ∃ a ∈ I, a ≠ 0 := by
  by_contra! hh
  exact h (le_bot_iff.mp (fun a ha => show a = 0 from hh a ha))

theorem noetherian_point [Subsingleton V] : IsNoetherianRing (HolGerm V) := by
  apply (isNoetherianRing_iff_ideal_fg _).mpr
  intro I
  by_cases h : I = ⊥
  · rw [h]; exact Submodule.fg_bot
  obtain ⟨a,ha,hn⟩ := exists_nonzero h
  have hu : value a ≠ 0 := by
    intro hz
    have h0 : a.representative 0 = 0 := (congrArg Germ.value a.representative_germ).trans hz
    apply hn
    apply Subtype.ext
    rw [← a.representative_germ]
    exact Germ.coe_eq.mpr (Eventually.of_forall (fun z => by rw [Subsingleton.elim z 0]; exact h0))
  rw [I.eq_top_of_isUnit_mem ha (isUnit_of_value_ne_zero _ hu)]
  exact Submodule.fg_def.mpr ⟨{1}, Set.finite_singleton _, Ideal.span_singleton_one⟩

variable [FiniteDimensional ℂ V]

theorem fg_of_distinguished [IsNoetherianRing (HolGerm V)]
    (I : Ideal (HolGerm (V × ℂ))) (P : (HolGerm V)[X])
    (hm : P.Monic) (hc : P.map value = X ^ P.natDegree) (hp : polynomial P ∈ I) :
    I.FG := by
  let J := Ideal.comap polynomial I
  have he : Ideal.map polynomial J = I := by
    apply le_antisymm Ideal.map_comap_le
    intro f hf
    obtain ⟨r,_,b,he⟩ := distinguished_division P hm hc f
    have hr : r ∈ J := by
      change polynomial r ∈ I
      rw [eq_sub_of_add_eq he.symm]
      exact I.sub_mem hf (I.mul_mem_right _ hp)
    rw [he]
    exact Ideal.add_mem _ (Ideal.mem_map_of_mem _ hr)
      (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (show P ∈ J from hp)))
  rw [← he]
  exact fg_image _ (IsNoetherian.noetherian J)

theorem noetherian_step [IsNoetherianRing (HolGerm V)] :
    IsNoetherianRing (HolGerm (V × ℂ)) := by
  apply (isNoetherianRing_iff_ideal_fg _).mpr
  intro I
  by_cases h : I = ⊥
  · rw [h]; exact Submodule.fg_bot
  obtain ⟨a,ha,hn⟩ := exists_nonzero h
  obtain ⟨L,hL⟩ := regular_direction_of_nonzero_germ a hn
  let f := fun z => a.representative (L z)
  have hf : AnalyticAt ℂ f 0 := a.representative_analytic.comp_of_eq (L.analyticAt 0) (map_zero L)
  obtain ⟨P,u,hP,hc,⟨v,hv⟩,he⟩ := prepared_polynomial_factor f hf hL
  let e := linearEquiv L
  have he' : e a = ofFun f hf := by
    apply Subtype.ext
    change a.val.compTendsto L (linear_tendsto_zero L) = _
    rw [← a.representative_germ]
    rfl
  let J := Ideal.map e I
  have hm : polynomial P ∈ J := by
    have hx := Ideal.mem_map_of_mem e ha
    rw [he',he,← hv] at hx
    simpa only [← mul_assoc,Units.inv_mul,one_mul] using J.mul_mem_left (↑v⁻¹) hx
  have hfg := fg_image e.symm.toRingHom (fg_of_distinguished J P hP hc hm)
  have hJ : J = Ideal.comap e.symm I := by
    rw [show Ideal.comap e.symm I = Ideal.map e (Ideal.comap e (Ideal.comap e.symm I))
        from (Ideal.map_comap_of_surjective e e.surjective _).symm]
    have heq : Ideal.comap e (Ideal.comap e.symm I) = I := by
      ext x
      simp [Ideal.mem_comap]
    rw [heq]
  change (Ideal.map e.symm J).FG at hfg
  rw [hJ,Ideal.map_comap_of_surjective _ e.symm.surjective] at hfg
  exact hfg

theorem noetherian (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] : IsNoetherianRing (HolGerm V) := by
  generalize hn : Module.finrank ℂ V = n
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := Module.finrank_zero_iff.mp hn
    exact noetherian_point
  | succ n ih =>
    let L : V ≃L[ℂ] ((Fin n → ℂ) × ℂ) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [hn,Module.finrank_prod])
    have := ih (Fin n → ℂ) (by simp)
    have := noetherian_step (V := Fin n → ℂ)
    exact isNoetherianRing_of_surjective _ _ (linearEquiv L).toRingHom (linearEquiv L).surjective

end Oka.HolGerm
