module

public import Oka.JetEquality

/-! Finite-dimensional quotients by all powers when the residue field is complex and the local ring is Noetherian. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetLength
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] [Module ℂ R] [IsScalarTower ℂ R R]
variable (J : Ideal R) (ev : R → ℂ)
variable (he : ∀ x, ev x • (1 : R) - x ∈ J)


def quotientMap {K L : Ideal R} (h : K ≤ L) : scalars K →ₗ[ℂ] scalars L :=
  (K.restrictScalars ℂ).mapQ (L.restrictScalars ℂ) LinearMap.id h

theorem quotient_surjective {K L : Ideal R} (h : K ≤ L) :
    Function.Surjective (quotientMap h) := by
  intro y
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨reduce K x,rfl⟩

include he

theorem next_layer (L : Ideal R) (x : R) (y : R) (hy : y ∈ L) :
    ev x • reduce (J*L) y = reduce (J*L) (x*y) := by
  change ev x • ((J*L).restrictScalars ℂ).mkQ y = _
  rw [← map_smul]
  apply sub_eq_zero.mp
  change ((J*L).restrictScalars ℂ).mkQ _ - ((J*L).restrictScalars ℂ).mkQ _ = 0
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have h := Ideal.mul_mem_mul (he x) hy
  rw [sub_mul,smul_mul_assoc,one_mul] at h
  exact h

theorem finite_step (L : Ideal R) (hL : L.FG) (h : FiniteDimensional ℂ (scalars L)) :
    FiniteDimensional ℂ (scalars (J*L)) := by
  obtain ⟨K,hK⟩ := hL
  let v := fun i : K => i.val
  have hv (i : K) : v i ∈ L := hK ▸ Ideal.subset_span i.property
  have hs : Submodule.span R (Set.range v) = L := by
    have e : Set.range v = (K : Set R) := by
      ext z
      exact ⟨by rintro ⟨i,rfl⟩; exact i.property,fun hz => ⟨⟨z,hz⟩,rfl⟩⟩
    rw [e]
    exact hK
  let f := Fintype.linearCombination ℂ (reduce (J*L) ∘ v)
  let g := quotientMap (show J*L ≤ L from Ideal.mul_le_right)
  apply Module.Finite.of_exact (f := f) (g := g) _ (quotient_surjective _)
  intro y
  constructor
  · obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    intro hx
    have hxl : x ∈ L := (Submodule.Quotient.mk_eq_zero (L.restrictScalars ℂ)).mp hx
    obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (hs.symm ▸ hxl :
      x ∈ Submodule.span R (Set.range v))
    refine ⟨ev ∘ a,?_⟩
    change (Fintype.linearCombination ℂ _ _) = ((J*L).restrictScalars ℂ).mkQ _
    rw [Fintype.linearCombination_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ => next_layer J ev he L _ _ (hv i)
  · rintro ⟨a,rfl⟩
    unfold f
    rw [Fintype.linearCombination_apply,map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    exact smul_eq_zero_of_right _ ((Submodule.Quotient.mk_eq_zero
      (L.restrictScalars ℂ)).mpr (hv i))

theorem finite_powers [IsNoetherianRing R] (n : ℕ) :
    FiniteDimensional ℂ (scalars (J^n)) := by
  induction n with
  | zero =>
    have h : Subsingleton (scalars (J^0)) := by
      apply _root_.subsingleton_of_forall_eq 0
      intro y
      obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ y
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change x ∈ J^0
      rw [pow_zero,Ideal.one_eq_top]
      exact Submodule.mem_top
    infer_instance
  | succ n ih =>
    rw [pow_succ']
    exact finite_step J ev he _ ((isNoetherianRing_iff_ideal_fg _).mp inferInstance _) ih

end Oka.Grauert.JetLength
