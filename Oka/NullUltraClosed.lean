module

public import Oka.NullUltraField

/-! Algebraic closedness of an ultrapower of the complex numbers by choosing roots where the degree is positive. -/

@[expose] public section
noncomputable section
namespace Oka.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open scoped Topology Classical ContDiff
open Set Filter Metric Polynomial HolGerm
variable {ι : Type} (U : Ultrafilter ι)

theorem point_roots (p : (ι → ℂ)[X]) {n : ℕ} (h : 0 < n)
    (hp : Germ.coeRingHom (U : Filter ι) (p.coeff n) ≠ 0) :
    ∃ w : ι → ℂ, Germ.coeRingHom (U : Filter ι) (p.eval w) = 0 := by
  let v := Pi.evalRingHom (fun _ : ι => ℂ)
  have e (i : ι) : ∃ z : ℂ, p.coeff n i ≠ 0 → (p.map (v i)).eval z = 0 := by
    by_cases he : p.coeff n i = 0
    · exact ⟨0,fun t => (t he).elim⟩
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (p.map (v i)) (by
      intro t
      have t' : (p.map (v i)).degree < (n : WithBot ℕ) := by
        rw [t]
        exact WithBot.coe_lt_coe.mpr h
      apply he
      have k := coeff_eq_zero_of_degree_lt t'
      rw [coeff_map] at k
      exact k)
    exact ⟨z,fun _ => hz⟩
  choose w hw using e
  refine ⟨w,(coe_zero U).mpr ((avoid U hp).mono fun i hi => ?_)⟩
  change v i (p.eval w) = 0
  rw [← eval₂_at_apply,← eval_map]
  exact hw i hi

theorem ultraClosed :
    let _ := ultraField U
    IsAlgClosed (Germ (U : Filter ι) ℂ) := by
  let _ := ultraField U
  apply IsAlgClosed.of_exists_root
  intro p hm hi
  obtain ⟨r,hr⟩ := Polynomial.map_surjective _ (coe_surjective U) p
  obtain ⟨w,hw⟩ := point_roots U r hi.natDegree_pos (by
    rw [← coeff_map,hr,hm.coeff_natDegree]
    exact one_ne_zero)
  refine ⟨Germ.coeRingHom (U : Filter ι) w,?_⟩
  rw [← hr,eval_map,eval₂_at_apply,hw]
end Oka.Nullstellensatz
