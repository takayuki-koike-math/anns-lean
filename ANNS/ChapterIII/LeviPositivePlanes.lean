module

public import ANNS.ChapterIII.InertiaCongruence

/-! # ANNS III.2.150. Two complementary dimension estimates from the inertia of a Hermitian form -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1560000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity

open ComplexTangent OneOne Hypersurface Sylvester Set Filter Matrix
open scoped ContDiff Topology Matrix ComplexConjugate ComplexOrder
variable {n m k q : ℕ} {A : Mat n} {P Q : Submodule ℂ (H n)}
open Module

theorem dimension (n : ℕ) : finrank ℂ (H n) = n := by
  simp [H]

theorem lower_plane (e : k ≤ finrank ℂ P) :
    ∃ Q : Submodule ℂ (H n), Q ≤ P ∧ finrank ℂ Q = k := by
  let m := finrank ℂ P - k
  let E : (H k × H m) ≃ₗ[ℂ] P := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod,dimension,dimension]
    exact Nat.add_sub_of_le e)
  let L := (P.subtype.comp E.toLinearMap).comp (LinearMap.inl ℂ (H k) (H m))
  have j : Function.Injective L := by
    intro u v h
    have s : E (u,0) = E (v,0) := Subtype.ext h
    exact congrArg Prod.fst (E.injective s)
  refine ⟨L.range,?_,(LinearMap.finrank_range_of_inj j).trans (dimension k)⟩
  rintro _ ⟨v,rfl⟩
  exact (E (v,0)).property

theorem split_positive (a : A.IsHermitian) :
    ∃ P Q : Submodule ℂ (H n), finrank ℂ P = (inertia A).1 ∧
      (∀ v ∈ P, v ≠ 0 → 0 < h A v v) ∧
      n ≤ (inertia A).1 + finrank ℂ Q ∧ (∀ v ∈ Q, h A v v ≤ 0) := by
  obtain ⟨U,r,hr,_⟩ := lemma_1_8 a
  let L := U.val.mulVecLin.comp (inc r)
  let T := (proj r).comp U.valᴴ.mulVecLin
  have left (v : data r) : T (L v) = v := by
    change proj r (U.valᴴ *ᵥ (U.val *ᵥ inc r v)) = v
    rw [mulVec_mulVec,show U.valᴴ * U.val = 1 from U.property.1,one_mulVec]
    exact funext (inc_pos v)
  have hj : Function.Injective L := Function.LeftInverse.injective (g := T) left
  have ht : finrank ℂ (data r) = Fintype.card (Pos r) := by
    simp [data]
  have identity (w : H n) :
      h A (U.val *ᵥ w) (U.val *ᵥ w) = (energy r w : ℂ) := by
    rw [← h_pull,hr,diagonal_energy]
  rw [card_pos hr]
  refine ⟨L.range,T.ker,(LinearMap.finrank_range_of_inj hj).trans ht,?_,?_,?_⟩
  · rintro _ ⟨u,rfl⟩ hu
    have u0 : u ≠ 0 := fun e => hu (e ▸ map_zero L)
    change 0 < h A (U.val *ᵥ inc r u) (U.val *ᵥ inc r u)
    rw [identity,Complex.zero_lt_real]
    exact energy_positive u0
  · have i := T.finrank_range_add_finrank_ker
    rw [dimension] at i
    exact i.ge.trans (Nat.add_le_add_right (T.range.finrank_le.trans_eq ht) _)
  intro v hv
  have i := identity (U.valᴴ *ᵥ v)
  rw [mulVec_mulVec,show U.val * U.valᴴ = 1 from U.property.2,one_mulVec] at i
  rw [i]
  exact Complex.nonpos_iff.mpr ⟨energy_nonpos hv,rfl⟩

theorem negative_count (a : A.IsHermitian) :
    (inertia (-A)).1 = (inertia A).2.1 := by
  simpa using congrArg Prod.fst (inertia_neg a (show (-1 : ℝ) < 0 by norm_num))

theorem neg_value (A : Mat n) (v : H n) : h (-A) v v = -h A v v := by
  rw [h_matrix,h_matrix,neg_mulVec,dotProduct_neg]

theorem dimension_bound (d : ∀ v ∈ P, v ≠ 0 → 0 < h A v v)
    (e : ∀ v ∈ Q, h A v v ≤ 0) : finrank ℂ P + finrank ℂ Q ≤ n := by
  refine le_trans ?_ (dimension n).le
  exact Submodule.finrank_add_finrank_le_of_disjoint
    (Submodule.disjoint_def.mpr fun v hp hq => by_contra fun j => (e v hq).not_gt (d v hp j))

end ANNS.ChapterIII.QConvexity

