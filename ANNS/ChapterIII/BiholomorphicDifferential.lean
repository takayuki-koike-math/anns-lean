module

public import ANNS.ChapterIII.Biholomorphic

/-! # ANNS III.1, pp.369–372. The inverse Jacobian and equality of dimensions -/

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

theorem left_deriv (h : Biholomorphic f g U V) (hp : p ∈ U) (v : E) :
    fderiv ℂ g (f p) (fderiv ℂ f p v) = v := by
  have he : g ∘ f =ᶠ[𝓝 p] id :=
    (h.source.eventually_mem hp).mono fun _ hy ↦ h.left hy
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp p (h.backward _ (h.map hp)).differentiableAt
    (h.forward _ hp).differentiableAt,fderiv_id] at hd
  exact DFunLike.congr_fun hd v

theorem right_deriv (h : Biholomorphic f g U V) (hp : p ∈ U) (w : F) :
    fderiv ℂ f p (fderiv ℂ g (f p) w) = w := by
  simpa only [h.left hp] using h.symm.left_deriv (h.map hp) w

def differential (h : Biholomorphic f g U V) (hp : p ∈ U) : E ≃L[ℂ] F where
  toFun := fderiv ℂ f p
  invFun := fderiv ℂ g (f p)
  left_inv := h.left_deriv hp
  right_inv := h.right_deriv hp
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun := (fderiv ℂ f p).continuous
  continuous_invFun := (fderiv ℂ g (f p)).continuous

variable {n m : ℕ} {D : Set (H n)} {T : Set (H m)}
    {a : H n} {P : H n → H m} {Q : H m → H n}

theorem dimension (h : Biholomorphic P Q D T) (hne : D.Nonempty) : n = m := by
  obtain ⟨z,hz⟩ := hne
  simpa [H,Module.finrank_pi] using (h.differential hz).toLinearEquiv.finrank_eq

theorem jacobian_product (h : Biholomorphic P Q D T) (ha : a ∈ D) :
    hol Q (P a) * hol P a = 1 := by
  rw [← hol_comp (h.backward _ (h.map ha)).differentiableAt (h.forward _ ha).differentiableAt]
  have he : Q ∘ P =ᶠ[𝓝 a] id := (h.source.eventually_mem ha).mono fun _ hy ↦ h.left hy
  rw [hol,he.fderiv_eq]
  exact hol_id a

variable {S : Set (H n)} {A B : H n → H n}

theorem inverse_matrix (h : Biholomorphic A B D S) (ha : a ∈ D) :
    hol B (A a) = (hol A a)⁻¹ := (Matrix.inv_eq_left_inv (h.jacobian_product ha)).symm

theorem det_ne (h : Biholomorphic A B D S) (ha : a ∈ D) :
    (hol A a).det ≠ 0 := by
  have h' := congrArg Matrix.det (h.jacobian_product ha)
  rw [Matrix.det_mul,Matrix.det_one] at h'
  exact right_ne_zero_of_mul_eq_one h'

end ANNS.ChapterIII.Biholomorphic
