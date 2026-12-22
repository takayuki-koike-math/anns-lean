module

public import ANNSUedaBridge.HermanSchwarzianLength

/-! # ANNS III.3.11. The next displacement in the first coordinate lies between zero and two. -/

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
namespace Herman
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
variable {f g : ℝ → ℝ} {K : ℝ}
theorem Circuit.lap_commute (c : Circuit V H θ) (n k : ℕ) (x : ℝ) :
    (lap V θ n:CircleDeg1Lift) ((lap V θ k:CircleDeg1Lift) x) =
      (lap V θ k:CircleDeg1Lift) ((lap V θ n:CircleDeg1Lift) x) := by
  apply (toOrderIso H).injective
  rw [coe_toOrderIso,c.lap_formula,c.lap_formula,c.lap_formula,c.lap_formula,add_right_comm]

def backwardLength (V : CircleDeg1Liftˣ) (θ : ℝ) (n : ℕ) (x : ℝ) :=
  (x-(lap V θ (n+1):CircleDeg1Lift) x) / minLength V θ n x

theorem FlatReturn.location (d : FlatReturn V H θ n x E u) (r : u ≤ 1/16) :
    x-2*minLength V θ n x < (lap V θ (n+1):CircleDeg1Lift) x := by
  apply (toOrderIso (lap V θ n)).lt_iff_lt.mp
  exact (d.before r).trans (d.minimum.choose_spec.cross x)

theorem FlatReturn.backward (d : FlatReturn V H θ n x E u) (r : u ≤ 1/16) :
    backwardLength V θ n x ∈ Ioo (0:ℝ) 2 :=
  ⟨div_pos (sub_pos.mpr (d.minimum.choose_spec.left x)) d.orbit.pos,
    (div_lt_iff₀ d.orbit.pos).mpr (by linarith [d.location r])⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
