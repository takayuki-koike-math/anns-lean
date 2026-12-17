module

public import ANNS.ChapterIII.HolomorphicInverse

/-! # ANNS III.1, pp.369–370. The triangular map (z,w) ↦ (z,F(z,w)) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

namespace ANNS.ChapterIII.Implicit

open Set Filter ComplexTangent Jacobian
open scoped Topology Classical ContDiff Matrix

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {U : Set E} {V : Set F} {W : Set G} {f : E → F} {g : F → E} {p : E}

variable {P : E × F → F} {a : E} {b : F} {D : Set (E × F)}

def block (P : E × F → F) (p : E × F) := (p.1,P p)

theorem analytic_block (h : AnalyticAt ℂ P (a,b)) : AnalyticAt ℂ (block P) (a,b) :=
  ((ContinuousLinearMap.fst ℂ E F).analyticAt _).prod h

theorem derivative_block (h : DifferentiableAt ℂ P (a,b)) (z : E) (w : F) :
    fderiv ℂ (block P) (a,b) (z,w) = (z, fderiv ℂ P (a,b) (z,w)) := by
  have hd := ((ContinuousLinearMap.fst ℂ E F).hasFDerivAt (x := (a,b))).prodMk h.hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv (z,w)

theorem derivative_right (h : DifferentiableAt ℂ P (a,b)) (w : F) :
    fderiv ℂ (fun y ↦ P (a,y)) b w = fderiv ℂ P (a,b) (0,w) := by
  have hd := h.hasFDerivAt.comp b (hasFDerivAt_prodMk_right (𝕜 := ℂ) a b)
  exact DFunLike.congr_fun hd.fderiv w

theorem block_bijective [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (h : DifferentiableAt ℂ P (a,b)) (hi : Function.Injective (fderiv ℂ (fun y ↦ P (a,y)) b)) :
    Function.Bijective (fderiv ℂ (block P) (a,b)) := by
  have hin : Function.Injective (fderiv ℂ (block P) (a,b)).toLinearMap := by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    rintro ⟨z,w⟩ h0
    change fderiv ℂ (block P) (a,b) (z,w) = 0 at h0
    rw [derivative_block h] at h0
    have hz : z = 0 := congrArg Prod.fst h0
    subst z
    have hw : w = 0 := hi (by rw [derivative_right h,map_zero]; exact congrArg Prod.snd h0)
    exact show (0,w) = (0:E × F) by rw [hw]; rfl
  exact ⟨hin,LinearMap.injective_iff_surjective.mp hin⟩

theorem block_inverse [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (hD : D ∈ 𝓝 (a,b)) (h : AnalyticAt ℂ P (a,b))
    (hi : Function.Injective (fderiv ℂ (fun y ↦ P (a,y)) b)) :
    ∃ r S T, (a,b) ∈ S ∧ (a,P (a,b)) ∈ T ∧ S ⊆ D ∧ Biholomorphic (block P) r S T := by
  obtain ⟨r,S,T,hs,ht,hsub,_,he⟩ := Biholomorphic.local_inverse (analytic_block h)
    (block_bijective h.differentiableAt hi) hD univ_mem
  exact ⟨r,S,T,hs,ht,hsub,he⟩

end ANNS.ChapterIII.Implicit
