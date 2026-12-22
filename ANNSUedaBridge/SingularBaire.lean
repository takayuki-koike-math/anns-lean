module

public import ANNSUedaBridge.SingularLevel
public import ANNSUedaBridge.SingularAbsolute

/-! # ANNS III.3.11. A dense set of irrational angles with singular conjugacies. -/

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

/-- Work in rotation-number space. No strict monotonicity at irrational
angles is needed: use a right endpoint of each rational level. -/
def strong (δ : ℝ) : Set ℝ := interior {x | ∀ t, angle t = x → Concentrated δ t}

theorem dense_strong (hc : Continuous angle) (hd : 0 < δ) : Dense (strong δ) := by
  apply dense_of_exists_between
  intro a b hab
  obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn hab
  obtain ⟨t,h₃,h₄⟩ := last_at_level hc r
  have l : (r.den:ℝ)*angle t = r.num := by
    have hp := r.den_pos
    rw [h₃,Rat.cast_def,mul_div_cancel₀ _ (by positivity)]
  obtain ⟨ε,hε,hv⟩ := Metric.mem_nhds_iff.mp (near_rational hc r.den_pos l hd)
  let y := t + ε/2
  have hy : t < y := by unfold y; linarith
  obtain ⟨z,lz,uz⟩ := exists_between (lt_min h₂ (h₄ y hy))
  refine ⟨z,mem_interior_iff_mem_nhds.mpr ?_,h₁.trans lz,uz.trans_le (min_le_left _ _)⟩
  filter_upwards [Ioo_mem_nhds lz (uz.trans_le (min_le_right _ _))] with w hw
  intro s he
  have hts : t < s := angle_mono.reflect_lt (by rw [h₃,he]; exact hw.1)
  have hsy : s < y := angle_mono.reflect_lt (by rw [he]; exact hw.2)
  apply hv
  rw [mem_ball,Real.dist_eq,abs_lt]
  unfold y at hsy
  constructor <;> linarith

def exceptional : Set ℝ :=
  {x | Irrational x ∧ ∀ t, angle t = x → ∀ H, Factor t H → Singular H}

theorem exceptional_dense (hc : Continuous angle) : Dense exceptional := by
  let U : ℕ ⊕ ℚ → Set ℝ := Sum.elim (fun n => strong (1/(n+1:ℝ)))
    (fun r => {(r:ℝ)}ᶜ)
  have h : Dense (⋂ i, U i) := by
    apply dense_iInter_of_isOpen
    · rintro (n|r)
      · exact isOpen_interior
      exact isClosed_singleton.isOpen_compl
    rintro (n|r)
    · exact dense_strong hc (by positivity)
    exact dense_compl_singleton (r:ℝ)
  apply h.mono
  intro x hx
  have t := mem_iInter.mp hx
  constructor
  · rintro ⟨r,hr⟩
    exact t (.inr r) (mem_singleton_iff.mpr hr.symm)
  intro v hv H he
  exact singular_of_all (fun n => interior_subset (t (.inl n)) v hv) he

end SingularAngle
end
end ANNS.ChapterIII.Dynamics
