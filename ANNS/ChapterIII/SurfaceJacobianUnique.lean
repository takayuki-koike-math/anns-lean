module

public import ANNS.ChapterIII.SurfaceJacobianAlong

/-! # ANNS III.2.71–72. Formal uniqueness of the chain rule in a local target -/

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

namespace AlongMap

variable {D E : A → B}

/-- Equality on parameters gives equality modulo every power. -/
theorem compare (h : AlongMap α f D) (k : AlongMap α f E) (hc : Coeff α)
    (hg : maximalIdeal A = Ideal.span {x,y})
    (hx : f x ∈ maximalIdeal B) (hy : f y ∈ maximalIdeal B)
    (h₁ : D x = E x) (h₂ : D y = E y) (n : ℕ) (a : A) :
    D a - E a ∈ maximalIdeal B ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    obtain ⟨c,he⟩ := hc a
    rw [hg] at he
    obtain ⟨r,t,hz⟩ := Ideal.mem_span_pair.mp he
    have e : a = α c + (r*x+t*y) := by rw [hz,add_sub_cancel]
    have hu : D a - E a = f x * (D r - E r) + f y * (D t - E t) := by
      rw [e,h.add,h.const,h.add,h.mul,h.mul,k.add,k.const,k.add,k.mul,k.mul,h₁,h₂]
      ring
    rw [hu,pow_succ']
    exact Ideal.add_mem _ (Ideal.mul_mem_mul hx (ih r)) (Ideal.mul_mem_mul hy (ih t))

theorem unique [IsNoetherianRing B] (h : AlongMap α f D) (k : AlongMap α f E)
    (hc : Coeff α) (hg : maximalIdeal A = Ideal.span {x,y})
    (hx : f x ∈ maximalIdeal B) (hy : f y ∈ maximalIdeal B)
    (h₁ : D x = E x) (h₂ : D y = E y) : D = E := by
  funext a
  have he : D a - E a ∈ ⨅ n : ℕ, maximalIdeal B ^ n :=
    (Ideal.span_singleton_le_iff_mem _).mp (le_iInf fun n =>
      (Ideal.span_singleton_le_iff_mem _).mpr (h.compare k hc hg hx hy h₁ h₂ n a))
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal B).ne_top,
    Ideal.mem_bot,sub_eq_zero] at he
  exact he

end AlongMap

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
