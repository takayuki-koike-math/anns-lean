module

public import ANNSUedaBridge.HermanAbelLocalInverse

/-! # ANNS III.3.11. Vertical rectangles about real representatives of a fundamental domain. -/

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
open CircleKAM CircleDeg1Lift
variable {V W : CircleDeg1Liftˣ} {b c : ℝ → ℝ} {x y t α r : ℝ} {m n : ℤ} {k : ℕ}
open Complex
variable {F G B : ℂ → ℂ} {z w : ℂ} {ε : ℝ} {A : ℝ ≃o ℝ}

/-- The interval of horizontal coordinates is independent of r. -/
def box (x r : ℝ) : Set ℂ := {z | |z.re-x| < 1/100 ∧ |z.im| < r+1}

theorem box_open (x r : ℝ) : IsOpen (box x r) :=
  (isOpen_lt (continuous_re.sub continuous_const).abs continuous_const).inter
    (strip_open (r+1))

theorem box_convex (x r : ℝ) : Convex ℝ (box x r) := by
  rw [show box x r =
      ({z : ℂ | x-1/100 < z.re} ∩ {z : ℂ | z.re < x+1/100}) ∩ strip (r+1) by
    ext z
    simp only [box,strip,mem_ofPred_eq,mem_inter_iff]
    rw [abs_lt]
    constructor
    · rintro ⟨⟨a,b⟩,d⟩
      exact ⟨⟨by linarith,by linarith⟩,d⟩
    rintro ⟨⟨a,b⟩,d⟩
    exact ⟨⟨by linarith,by linarith⟩,d⟩]
  exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
    (open_band_convex _)

theorem box_in (x : ℝ) (hz : |z.im| < r+1) (e : z.re = x) : z ∈ box x r := by
  exact ⟨by rw [e,sub_self,abs_zero];norm_num,hz⟩

theorem box_magnitude (h : x ∈ Icc (-1:ℝ) 0) (p : z ∈ box x r) : ‖z‖ ≤ r+3 := by
  have u : |z.re| ≤ 2 := abs_le.mpr (by
    constructor <;> linarith [h.1,h.2,abs_lt.mp p.1])
  linarith [norm_le_abs_re_add_abs_im z,p.2]

theorem box_input (h : x ∈ Icc (-1:ℝ) 0) (p : z ∈ box x r) :
    (-z).re ∈ longInterval := by
  rw [neg_re]
  constructor <;> linarith [abs_lt.mp p.1,h.1,h.2]

end Herman
end
end ANNS.ChapterIII.Dynamics
