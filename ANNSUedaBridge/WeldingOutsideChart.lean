module

public import ANNSUedaBridge.WeldingExteriorRiemann

/-! # ANNS III.3.11. Biholomorphic equivalence of the exterior domains. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII

theorem JordanDisk.zero_mem (j : f 0 = 0) : (0:ℂ) ∈ filled f :=
  ⟨0,ball_inside (mem_ball_self zero_lt_one),j⟩

theorem exterior_inv (j : f 0 = 0) (m : x ∉ filled f) :
    x⁻¹ ∈ basin f ∧ x⁻¹ ≠ 0 :=
  ⟨Or.inr (by rwa [inv_inv]),inv_ne_zero fun e => m (e.symm ▸ JordanDisk.zero_mem j)⟩

theorem exterior_biholo (q : JordanDisk f) (j : f 0 = 0)
    (h : Biholomorphic G F (ball 0 1) (basin f)) (b : G 0 = 0) (c : F 0 = 0) :
    Biholomorphic (reciprocal G) (reciprocal F) ocean (filled f)ᶜ := by
  have n (x : ℂ) (hx : x ∈ ocean) : G x⁻¹ ≠ 0 :=
    fun e => inv_ne_zero (ocean_ne hx)
      (h.bijOn.injOn (inv_small hx) (mem_ball_self zero_lt_one) (e.trans b.symm))
  have i (y : ℂ) (hy : y ∉ filled f) : F y⁻¹ ≠ 0 :=
    fun e => (exterior_inv j hy).2
      (h.symm.bijOn.injOn (exterior_inv j hy).1 (basin_zero f) (e.trans c.symm))
  refine ⟨isOpen_lt continuous_const continuous_norm,q.precompact.isClosed.isOpen_compl,
    reciprocal_hol h.forward n,?_,?_,?_,?_,?_⟩
  · intro y hy
    exact ((h.backward _ (exterior_inv j hy).1).comp
      (analyticAt_id.inv (fun e => hy ((show y = 0 from e).symm ▸ JordanDisk.zero_mem j)))).inv (i y hy)
  · intro x hx
    exact (h.map (inv_small hx)).resolve_left (n x hx)
  · intro y hy
    exact inv_large (h.invMap (exterior_inv j hy).1) (i y hy)
  · intro x hx
    rw [reciprocal,reciprocal,inv_inv,h.left (inv_small hx),inv_inv]
  intro y hy
  rw [reciprocal,reciprocal,inv_inv,h.right (exterior_inv j hy).1,inv_inv]

theorem JordanDisk.exterior_chart (p : JordanDisk f) (j : f 0 = 0) :
    ∃ g h : ℂ → ℂ, Biholomorphic g h ocean (filled f)ᶜ ∧
      Tendsto g (cocompact ℂ) (cocompact ℂ) := by
  obtain ⟨F,G,c,b⟩ := p.uniformize j
  have e : G 0 = 0 := by simpa only [b] using c.left (basin_zero f)
  exact ⟨_,_,exterior_biholo p j c.symm e b,
    reciprocal_infinity (c.backward _ (mem_ball_self zero_lt_one)) e c.symm.bijOn.injOn⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
