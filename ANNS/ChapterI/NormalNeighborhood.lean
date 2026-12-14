module

public import ANNS.ChapterI.SprayDifferential

/-! # I.8.3–6. Normal coordinates obtained by solving the initial-value problem -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.NormalGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Spray

variable {S : Spray E}

variable [FiniteDimensional ℝ E] [CompleteSpace E]

def Family.exponential (F : Family S) (x : E) (v : E) := F.endPoint (x,v)

theorem Family.exponential_deriv (F : Family S) {x : E} (hx : (x,0) ∈ F.base) :
    fderiv ℝ (F.exponential x) 0=ContinuousLinearMap.id ℝ E := by
  have hd := (F.endPoint_smooth.contDiffAt (F.open_base.mem_nhds hx)).differentiableAt (by simp)
  have hc := hd.hasFDerivAt.comp (0:E)
    ((hasFDerivAt_const (𝕜:=ℝ) x (0:E)).prodMk (hasFDerivAt_id _))
  have he : fderiv ℝ (F.exponential x) 0=_ := hc.fderiv
  rw [he]
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ F.endPoint (x,0) (0,v)=v
  exact F.vderiv hx v

/-- A single open partial homeomorphism and actual time-one geodesics on its source. -/
structure NormalChart (S : Spray E) (x : E) where
  family : Family S
  coord : OpenPartialHomeomorph E E
  origin : 0 ∈ coord.source
  inside : ∀ v ∈ coord.source, (x,v) ∈ family.base
  exp_eq : ∀ v,coord v=family.exponential x v
  smooth : ContDiffOn ℝ ∞ coord coord.source
  inverse_smooth : ContDiffOn ℝ ∞ coord.symm coord.target

theorem normal_exists {x : E} (hx : x ∈ S.domain) : Nonempty (NormalChart S x) := by
  obtain ⟨F,hF⟩ := family_exists hx
  let U := (fun v ↦ (x,v)) ⁻¹' F.base
  have ho : IsOpen U := F.open_base.preimage (continuous_const.prodMk continuous_id)
  have hs : ContDiffOn ℝ ∞ (F.exponential x) U :=
    F.endPoint_smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ h ↦ h)
  have hi : (fderiv ℝ (F.exponential x) 0).IsInvertible := by
    rw [F.exponential_deriv hF]
    exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
  obtain ⟨e,h0,he,heq,hf,hg⟩ := SmoothLocalInverse.exists_coordinates ho hs (a:=0) hF hi
  exact ⟨⟨F,e,h0,fun _ hv ↦ he hv,heq,hf,hg⟩⟩

namespace NormalChart

variable {x : E} (e : NormalChart S x)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem center : e.coord 0=x := by
  rw [e.exp_eq];exact e.family.zero (e.inside _ e.origin)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem subset : e.coord.target ⊆ S.domain := by
  intro y hy
  rw [← e.coord.right_inv hy,e.exp_eq]
  exact e.family.target (e.inside _ (e.coord.map_target hy))

theorem derivative : fderiv ℝ e.coord 0=ContinuousLinearMap.id ℝ E := by
  rw [funext e.exp_eq]
  exact e.family.exponential_deriv (e.inside _ e.origin)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem geodesic {v : E} (hv : v ∈ e.coord.source) :
    ∃ γ : ℝ → E × E, γ 0=(x,v) ∧ (γ 1).1=e.coord v ∧
      ∀ t ∈ Ioo (-2:ℝ) 2, S.Solves γ t :=
  ⟨_,e.family.initial _ (e.inside _ hv),(e.exp_eq v).symm,e.family.solves _ (e.inside _ hv)⟩

end NormalChart

end Spray

end ANNS.NormalGeometry
