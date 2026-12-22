module

public import ANNS.ChapterIII.SurfaceJacobianReduced

/-! # ANNS III.2.71–72. Jacobian descent for an arbitrary reduced surface curve germ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open scoped ENat
open IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {f : A →+* B} {x y a b z : A} {s t w : B} {m n k : ℕ}
variable [IsLocalRing A] [IsLocalRing B]
variable [IsNoetherianRing B] [IsDomain B]

theorem transform_isolated (h : Chart f x y s t) (hc : Coeff α) (hf : HasFrame α)
    (hβ : HasFrame β) (e : ∀ c, f (α c) = β c)
    (hm : Exact a (m+1)) (he : f a = s ^ (m+1) * w)
    (hi : maximalIdeal A ≤ (jac α a).radical) :
    maximalIdeal B ≤ (jac β w).radical := by
  obtain ⟨d⟩ := hβ.pair h.above
  exact (h.isolated (hm.jac_order hf) hi).trans (Ideal.radical_mono (weak_jac h hc e d he))

theorem transform_reduced [UniqueFactorizationMonoid B] (h : Chart f x y s t)
    (hc : Coeff α) (hf : HasFrame α) (hβ : HasFrame β) (e : ∀ c, f (α c) = β c)
    (hm : Exact a (m+1)) (he : f a = s ^ (m+1) * w)
    (hi : maximalIdeal A ≤ (jac α a).radical) : (Ideal.span {w}).IsRadical := by
  have hn := strict_coprime h hβ hm he
  exact reduced_of_isolated hβ (fun hz => hn (hz.symm ▸ dvd_zero s))
    (transform_isolated h hc hf hβ e hm he hi)

variable [IsNoetherianRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [UniqueFactorizationMonoid B]

/-- At any point above a singular point, a reduced equation divides out
exactly its order along the exceptional line. Its residual equation is
again reduced and the Tjurina number decreases strictly. -/
theorem singular_step (h : Chart f x y s t) (hc : Coeff α) (hf : HasFrame α)
    (hβ : HasFrame β) (e : ∀ c, f (α c) = β c) (hd : ringKrullDim A ≤ 2)
    (hn : a ≠ 0) (hr : (Ideal.span {a}).IsRadical) (ha : a ∈ maximalIdeal A ^ 2) :
    ∃ m w, Exact a (m+1) ∧ f a = s ^ (m+1) * w ∧ ¬ s ∣ w ∧
      (Ideal.span {w}).IsRadical ∧ maximalIdeal B ≤ (Ideal.span {s,w}).radical ∧
      maximalIdeal B ≤ (jac β w).radical ∧
      Module.length B (B ⧸ jac β w) + 1 ≤ Module.length A (A ⧸ jac α a) ∧
      Module.length A (A ⧸ jac α a) < ⊤ := by
  have hi := jac_isolated hf hd hn hr
  have hu : a ∈ maximalIdeal A := Ideal.pow_le_self (by decide : 2 ≠ 0) ha
  obtain ⟨m,hm⟩ := exact_order hn hu
  obtain ⟨w,he⟩ := h.divides hm.mem
  obtain ⟨d⟩ := hβ.pair h.above
  have hj : jac α a ≠ ⊤ := fun ht => (jac_unit_iff hf hu).mp ht ha
  obtain ⟨hl,hs⟩ := jac_drop h hc hf e d he hm hj hi
  refine ⟨m,w,hm,he,strict_coprime h hβ hm he,transform_reduced h hc hf hβ e hm he hi,
    strict_intersection h hm he,hl,?_,jac_finite hf hd hn hr⟩
  rw [quotient_length,quotient_length]
  exact hs

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
