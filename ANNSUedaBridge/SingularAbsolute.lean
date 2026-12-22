module

public import ANNSUedaBridge.SingularDisjoint

/-! # ANNS III.3.11. Failure of absolute continuity in both directions. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace SingularAngle
open CircleDeg1Lift
variable {a b t x y r δ ε : ℝ} {F H : CircleDeg1Lift} {p : ℤ} {q m i n : ℕ}

/-- The lift concentrates most of its variation on sets of arbitrarily
small total length. This quantifies the obstruction in III.3.11. -/
def Singular (H : CircleDeg1Lift) : Prop :=
  ∀ δ > 0, ∃ (m : ℕ) (s : Finset ℕ), 0 < m ∧ s ⊆ Finset.range m ∧
    mass id m s < δ ∧ mass H m (Finset.range m \ s) < δ

theorem Singular.not_ac (b : Singular H) : ¬ AbsolutelyContinuousOnInterval H 0 1 := by
  intro h
  obtain ⟨δ,hd,t⟩ := ac_bound monotone_id H.monotone h (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨m,s,hm,hs,l,r⟩ := b (min δ (1/2)) (lt_min hd (by norm_num))
  have v := total H hm hs
  have w : H 1 = H 0+1 := by simpa only [zero_add] using H.map_add_one 0
  have j : mass H m s < 1/2 := t _ hm _ hs (lt_of_lt_of_le l (min_le_left _ _))
  linarith [lt_of_lt_of_le r (min_le_right _ _)]

theorem Singular.inverse_not_ac (b : Singular H) (e : LeftInverse F H) :
    ¬ AbsolutelyContinuousOnInterval F (H 0) (H 1) := by
  intro h
  obtain ⟨δ,hd,t⟩ := ac_bound H.monotone F.monotone h (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨m,s,hm,hs,l,r⟩ := b (min δ (1/2)) (lt_min hd (by norm_num))
  have v := total id hm hs
  have j := t _ hm _ Finset.sdiff_subset (lt_of_lt_of_le r (min_le_left _ _))
  rw [show (F:ℝ → ℝ) ∘ H = id from funext e] at j
  simp only [id_eq] at v
  linarith [lt_of_lt_of_le l (min_le_right _ _)]

theorem singular_of_all (h : ∀ n : ℕ, Concentrated (1/(n+1:ℝ)) t) (e : Factor t H) :
    Singular H := by
  intro δ hd
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
  obtain ⟨m,s,hm,hs,l,r⟩ := h n
  exact ⟨m,s,hm,hs,l.trans hn,(r H e).trans hn⟩

end SingularAngle
end
end ANNS.ChapterIII.Dynamics
