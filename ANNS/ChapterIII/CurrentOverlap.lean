module

public import ANNS.ChapterIII.HolomorphicDistributions
public import ANNS.ChapterIII.BiholomorphicDifferential
public import ANNS.ChapterIII.CurrentDolbeault

/-! # ANNS III.2.114. Transport also for charts with empty overlap and distinct dimensions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

variable {m : ℕ} {V' : Opens (H m)} {F : H n → H m} {G : H m → H n}

theorem transport_exists (h : Biholomorphic F G U V') :
    ∃ L : Field (Current V') m →ₗ[ℂ] Field (Current U) n,
      (∀ S η,action U (L S) η = action V' S (pullTest h.symm η)) ∧
      (∀ S,L (onCurrents V' .anti S) = onCurrents U .anti (L S)) ∧
      (∀ ⦃p q⦄,∀ S ∈ forms (Current V') m p q,L S ∈ forms (Current U) n p q) := by
  by_cases he : (U : Set (H n)).Nonempty
  · obtain rfl := h.dimension he
    exact ⟨pullCurrent h,pullCurrent_action h,formula_125_currents h .anti,
      fun _ _ _ hs ↦ pullCurrent_mem h hs⟩
  refine ⟨0,?_,fun _ ↦ (map_zero _).symm,fun _ _ _ _ ↦ Submodule.zero_mem _⟩
  intro S η
  have hz : η = 0 := by
    apply includeForm_injective
    apply evaluate_ext
    exact fun z hz ↦ (he ⟨z,hz⟩).elim
  rw [hz,map_zero,map_zero,map_zero]

def transport (h : Biholomorphic F G U V') :
    Field (Current V') m →ₗ[ℂ] Field (Current U) n := (transport_exists h).choose

theorem transport_action (h : Biholomorphic F G U V') (S : Field (Current V') m)
    (η : Field (Test U) n) :
    action U (transport h S) η = action V' S (pullTest h.symm η) :=
  (transport_exists h).choose_spec.1 _ _

theorem transport_commutes (h : Biholomorphic F G U V') (S : Field (Current V') m) :
    transport h (onCurrents V' .anti S) = onCurrents U .anti (transport h S) :=
  (transport_exists h).choose_spec.2.1 _

theorem transport_type (h : Biholomorphic F G U V') {S : Field (Current V') m}
    (hs : S ∈ forms (Current V') m p q) : transport h S ∈ forms (Current U) n p q :=
  (transport_exists h).choose_spec.2.2 _ hs

end ANNS.ChapterIII.LocalDolbeault
