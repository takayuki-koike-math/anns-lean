module

public import ANNS.ChapterIII.HolomorphicVector
public import ANNS.ChapterIII.BiholomorphicGerm

/-! # ANNS III.1, pp.369–370. The holomorphic inverse function theorem and its derivative -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

namespace ANNS.ChapterIII.Biholomorphic

open Set Filter ComplexTangent Jacobian
open scoped Topology Classical ContDiff Matrix

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {U : Set E} {V : Set F} {W : Set G} {f : E → F} {g : F → E} {p : E}

variable {n : ℕ} {D : Set (H n)} {A : H n → H n} {a : H n}

theorem det_bijective (A : H n → H n) (a : H n) :
    (hol A a).det ≠ 0 ↔ Function.Bijective (fderiv ℂ A a) := by
  rw [det_hol,← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot]
  exact ⟨fun h ↦ ⟨h,LinearMap.injective_iff_surjective.mp h⟩,fun h ↦ h.1⟩

/-- No positivity-of-dimension assumption is used. -/
theorem inverse_theorem (ho : IsOpen D) (hf : DifferentiableOn ℂ A D) (ha : a ∈ D)
    (hd : (hol A a).det ≠ 0) :
    ∃ B U V, a ∈ U ∧ A a ∈ V ∧ U ⊆ D ∧ Biholomorphic A B U V ∧
      BijOn A U V ∧ ∀ z ∈ U, hol B (A z) = (hol A z)⁻¹ := by
  have h : AnalyticAt ℂ A a := analytic_map ho hf _ ha
  obtain ⟨B,U,V,hu,hv,hs,_,he⟩ := local_inverse h ((det_bijective A a).mp hd)
    (ho.mem_nhds ha) univ_mem
  exact ⟨B,U,V,hu,hv,hs,he,he.bijOn,fun _ hx ↦ he.inverse_matrix hx⟩

end ANNS.ChapterIII.Biholomorphic
