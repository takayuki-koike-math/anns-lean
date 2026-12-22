module

public import ANNSUedaBridge.SingularReturns
public import ANNSUedaBridge.SingularMesh

/-! # ANNS III.3.11. Concentration on short unions of mesh intervals. -/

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

def mass (g : ℝ → ℝ) (m : ℕ) (s : Finset ℕ) :=
  ∑ i ∈ s, (g (node m (i+1)) - g (node m i))

theorem length (m : ℕ) (s : Finset ℕ) : mass id m s = s.card / (m:ℝ) := by
  simp [mass,node_length,div_eq_mul_inv]

theorem total {s : Finset ℕ} (g : ℝ → ℝ) (hm : 0 < m) (hs : s ⊆ Finset.range m) :
    mass g m (Finset.range m \ s) + mass g m s = g 1 - g 0 := by
  rw [mass,mass,Finset.sum_sdiff hs,Finset.sum_range_sub
    (fun i => g (node m i)),node_last hm,node_zero]

/-- A finite witness, common to all nondecreasing degree-one factors at
this parameter. Short intervals indexed by s carry almost all the change. -/
def Concentrated (δ t : ℝ) : Prop :=
  ∃ (m : ℕ) (s : Finset ℕ), 0 < m ∧ s ⊆ Finset.range m ∧ mass id m s < δ ∧
    ∀ H, Factor t H → mass H m (Finset.range m \ s) < δ

theorem mass_small {s : Finset ℕ} (g : ℝ → ℝ)
    (hs : s ⊆ Finset.range m) (he : 0 < δ)
    (h : ∀ i ∈ s, g (node m (i+1)) - g (node m i) < δ/(m+1:ℝ)) :
    mass g m s < δ := by
  have b := Finset.sum_le_card_nsmul s (fun i => g (node m (i+1)) - g (node m i))
    (δ/(m+1:ℝ)) (fun i hi => (h i hi).le)
  rw [nsmul_eq_mul,← mul_div_assoc] at b
  have h₁ := Finset.card_le_card hs
  rw [Finset.card_range] at h₁
  apply lt_of_le_of_lt b
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [(show (s.card:ℝ) ≤ m by exact_mod_cast h₁)]

end SingularAngle
end
end ANNS.ChapterIII.Dynamics
