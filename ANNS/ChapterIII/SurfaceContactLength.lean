module

public import ANNS.ChapterIII.SurfaceParametersCompact

/-! # ANNS III.2.71–72. Length of the quotient after adjoining one equation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open scoped ENat
open IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B] {a b x y z : A} {s t v w u : B}
  {f : A →+* B} {J K : Ideal A} {m n k : ℕ}

theorem split_length (h : K ≤ J) (ha : a ∈ J)
    (hc : ∀ z ∈ J, ∃ c, z - a*c ∈ K) :
    Order.coheight K = Order.coheight (residual K a) + Order.coheight J := by
  let f : A →ₗ[A] (A ⧸ K) := K.mkQ.comp (LinearMap.mulLeft A a)
  let g : (A ⧸ K) →ₗ[A] (A ⧸ J) := (Ideal.Quotient.factorₐ A h).toLinearMap
  have hf (z : A) : f z = Ideal.Quotient.mk K (a*z) := rfl
  have hg (z : A) : g (Ideal.Quotient.mk K z) = Ideal.Quotient.mk J z :=
    Ideal.Quotient.factor_mk h z
  have h₁ : LinearMap.ker f = residual K a := by
    ext z
    rw [LinearMap.mem_ker,hf,Ideal.Quotient.eq_zero_iff_mem,mem_residual]
  have h₂ : LinearMap.ker g = LinearMap.range f := by
    ext w
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [LinearMap.mem_ker,hg,Ideal.Quotient.eq_zero_iff_mem,LinearMap.mem_range]
    constructor
    · intro hz
      obtain ⟨c,he⟩ := hc z hz
      refine ⟨c,?_⟩
      rw [hf,eq_comm]
      exact Ideal.Quotient.eq.mpr he
    rintro ⟨c,he⟩
    have he' := congrArg g he
    rw [hf,hg,hg,Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_right c ha)] at he'
    exact Ideal.Quotient.eq_zero_iff_mem.mp he'.symm
  have h₃ : Function.Surjective g := Ideal.Quotient.factor_surjective h
  have eq := Module.length_eq_add_of_exact _ g (LinearMap.ker g).subtype_injective h₃
    (LinearMap.exact_subtype_ker_map g)
  rw [h₂,← (LinearMap.quotKerEquivRange f).length_eq,h₁] at eq
  rw [← quotient_length,← quotient_length,← quotient_length]
  exact eq

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
