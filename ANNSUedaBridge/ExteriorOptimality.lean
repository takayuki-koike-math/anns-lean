module

public import ANNSUedaBridge.ExteriorAnalytic

/-! # ANNS III.3.11. Local sharpness for every strip conditional only on the compactum data. -/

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
open CircleKAM
variable {θ r ε : ℝ}

/-- The converse under the indicated input from III.3.18–20 and (266).
The forward construction does not use that input. -/
theorem remark_3_11_local_optimal (h : Irrational θ) (p : 0 < r)
    (a : ¬ IsBrjuno θ → QuadraticCompacta θ) :
    LocalOnStrip θ r ↔ IsBrjuno θ := by
  refine ⟨?_,fun b => local_on_strip h b p⟩
  rintro ⟨ε,e,m⟩
  by_contra b
  obtain ⟨V,F,n,u,v,w,o⟩ := (wide_iff_close θ _).mp ((a b).wide b) r p ε e
  obtain ⟨k,s,_,t⟩ := m V F n u v w
  exact o _ k k.surjective t s

/-- A real analytic circle diffeomorphism, with no surjective analytic
semiconjugacy from any rotation, under the same compactum input. -/
theorem remark_3_11_local_failure (a : QuadraticCompacta θ) (b : ¬ IsBrjuno θ)
    (p : 0 < r) (e : 0 < ε) :
    ∃ (g : Circle ≃ₜ Circle) (pr : PreservesUnitOrientation g)
      (V : CircleDeg1Liftˣ) (F : ℂ → ℂ),
      Collar.RealAnalytic g pr ∧ unitRotationNumber pr = θ ∧
      Wide V F θ r ∧ (∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x)) ∧
      (∀ z ∈ band r, ‖F z - (z+θ)‖ < ε) ∧
      ∀ (μ : Circle) (ℓ : Circle → Circle), Surjective ℓ →
        (∀ z, g (ℓ z) = ℓ (μ*z)) → ¬ Welding.HolomorphicTrace ℓ := by
  obtain ⟨V,F,d,c,n,w,t,_⟩ := a.counterexample b p e
  exact ⟨_,unitCircleHomeomorph_positive V,V,F,w,n,d,point_map V,c,t⟩

end
end ANNS.ChapterIII.Dynamics
