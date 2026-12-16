module

public import ANNS.ChapterIII.HardySphere

/-! # ANNS III.1, formula (115). Powers of linear functionals on the sphere -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

theorem basis_at (i : ι) (x : S ι) :
    ∃ b : OrthonormalBasis ι ℂ (W ι), b i = x := by
  let v : ι → W ι := fun _ ↦ x
  have h : Orthonormal ℂ (({i} : Set ι).domRestrict v) :=
    orthonormal_subsingleton_iff.mpr (fun _ ↦ sphere_norm x)
  obtain ⟨b,hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp [W])
  exact ⟨b,hb i rfl⟩

theorem unitary_transitive [Nonempty ι] (x y : S ι) : ∃ L : UnitaryMap ι, L x = y := by
  let i : ι := Classical.arbitrary _
  obtain ⟨b,hx⟩ := basis_at i x
  obtain ⟨c,hy⟩ := basis_at i y
  exact ⟨b.repr.trans c.repr.symm, by rw [← hx,← hy];simp⟩

def linearMoment (v : W ι) (k : ℕ) : ℝ :=
  ∫ z : S ι, ‖inner ℂ v z.val ^ k‖ ^ 2 ∂area ι

theorem linearMoment_invariant (v : W ι) (k : ℕ) (L : UnitaryMap ι) :
    linearMoment (L v) k = linearMoment v k := by
  unfold linearMoment
  rw [← integral_rotate L (fun z ↦ ‖inner ℂ (L v) z.val ^ k‖ ^ 2)]
  simp only [rotate_apply,L.inner_map_map]

theorem linearMoment_eq [Nonempty ι] (u : S ι) (v : W ι) (k : ℕ) :
    linearMoment v k = (‖v‖ ^ 2) ^ k * linearMoment u.val k := by
  obtain ⟨w,hw⟩ : ∃ w : S ι, v = (‖v‖ : ℂ) • w.val := by
    by_cases hv : v = 0
    · exact ⟨u,by simp [hv]⟩
    have hn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
    refine ⟨⟨(‖v‖ : ℂ)⁻¹ • v,?_⟩,(smul_inv_smul₀ hn v).symm⟩
    rw [mem_sphere,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨L,hL⟩ := unitary_transitive u w
  have e : linearMoment w.val k = linearMoment u.val k := hL ▸ linearMoment_invariant _ k L
  conv_lhs => rw [hw]
  rw [← e,linearMoment,linearMoment,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [inner_smul_left,Complex.conj_ofReal,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_norm,norm_pow,mul_pow,mul_pow,← pow_mul ‖v‖,← pow_mul ‖v‖,Nat.mul_comm k]

end ANNS.ChapterIII.Hardy
