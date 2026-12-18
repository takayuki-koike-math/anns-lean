module

public import Oka.JetEquality
public import Oka.JointGenericFreeness

/-! Linear combinations modulo an arbitrary ideal. The resulting isomorphism is linear over the quotient ring without any finite length hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] (J : Ideal R)
variable {X : Type} [AddCommGroup X] [Module R X] {I : Type} [Fintype I] (v : I → X)

abbrev reducedVectors (X : Type) [AddCommGroup X] [Module R X] := X ⧸ (J • (⊤ : Submodule R X))

abbrev vector (j : I) : reducedVectors J X :=
  (J • (⊤ : Submodule R X)).mkQ (v j)

abbrev columns := Fintype.linearCombination (R ⧸ J) (vector J v)

theorem columns_lift (w : I → R) :
    columns J v (Ideal.Quotient.mk J ∘ w) =
      (J • (⊤ : Submodule R X)).mkQ (Fintype.linearCombination R v w) := by
  rw [columns,Fintype.linearCombination_apply,Fintype.linearCombination_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

variable (h : Function.Surjective (Fintype.linearCombination R v))

include h
theorem columns_bijective (e : JetLength.condition J v) :
    Function.Bijective (columns J v) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    choose a ha using fun i => Ideal.Quotient.mk_surjective (I := J) (x i)
    have u : Ideal.Quotient.mk J ∘ a = x := funext ha
    rw [← u,columns_lift,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hx
    let d := Fintype.linearCombination R v
    have eq : Submodule.map d (J • (⊤ : Submodule R (I → R))) = J • (⊤ : Submodule R X) := by
      rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr h]
    rw [← eq] at hx
    obtain ⟨w,hw,k⟩ := hx
    have t : d (a-w) = 0 := by rw [map_sub,k]; exact sub_self _
    funext i
    rw [← ha i]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have z : a i - w i ∈ J := e _ t i
    exact (sub_add_cancel (a i) (w i)) ▸ J.add_mem z (JetLength.coefficients J hw i)
  intro y
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨w,rfl⟩ := h x
  exact ⟨_,columns_lift J v w⟩

def columnBasis (e : JetLength.condition J v) : Module.Basis I (R ⧸ J) (reducedVectors J X) :=
  Module.Basis.mk (linearIndependent_iff_injective_fintypeLinearCombination.mpr
    (columns_bijective J v h e).1)
    (by rw [← Fintype.range_linearCombination,LinearMap.range_eq_top.mpr
      (columns_bijective J v h e).2])
end Oka.Grauert.Components
