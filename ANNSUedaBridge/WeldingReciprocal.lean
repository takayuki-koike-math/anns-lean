module

public import ANNSUedaBridge.WeldingAngular

/-! # ANNS III.3.11. Inverse derivatives up to the boundary. -/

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

theorem inverse_within (hx : x ∈ U) (h : HasDerivWithinAt f d V (g x)) (p : d ≠ 0)
    (u : Tendsto g (𝓝[U] x) (𝓝[V] (g x))) (v : ∀ᶠ y in 𝓝[U] x, f (g y) = y) :
    HasDerivWithinAt g d⁻¹ U x := by
  have i := v.self_of_nhdsWithin hx
  have r := nhdsWithin_mono x (sdiff_subset (s:=U) (t:={x}))
  have a := v.filter_mono r
  have b : Tendsto g (𝓝[U \ {x}] x) (𝓝[V \ {g x}] (g x)) := by
    obtain ⟨w,t⟩ := tendsto_nhdsWithin_iff.mp u
    refine tendsto_nhdsWithin_iff.mpr ⟨w.mono_left r,?_⟩
    filter_upwards [a,t.filter_mono r,self_mem_nhdsWithin] with y e hy q
    exact ⟨hy,fun z => q.2 (e.symm.trans ((congrArg f (show g y = g x from z)).trans i))⟩
  rw [hasDerivWithinAt_iff_tendsto_slope] at h ⊢
  apply ((h.comp b).inv₀ p).congr'
  filter_upwards [a] with y hy
  rw [comp_apply,slope_def_field,slope_def_field,hy,i,inv_div]

theorem Positive.inverse (s : Positive k) (q : ContinuousOn l rim)
    (m : MapsTo l rim rim) (t : RightInvOn l k rim) : Positive l := by
  intro x hx
  obtain ⟨r,d,w,p,e⟩ := s _ (m hx)
  rw [t hx] at e
  have u := Complex.ofReal_ne_zero.mpr w.ne'
  have h : d ≠ 0 := fun hd =>
    (mul_ne_zero u (unit_ne hx)) (e.symm.trans (by rw [hd,mul_zero]))
  refine ⟨r⁻¹,d⁻¹,inv_pos.mpr w,inverse_within hx p h
    ((q _ hx).tendsto_nhdsWithin m) (eventually_nhdsWithin_iff.mpr
      (Eventually.of_forall fun _ hy => t hy)),?_⟩
  rw [Complex.ofReal_inv]
  field_simp
  rw [mul_comm x,mul_comm d,e]

end Welding
end
end ANNS.ChapterIII.Dynamics
