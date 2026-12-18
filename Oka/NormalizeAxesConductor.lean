module

public import Oka.Crossing
public import Oka.NormalizeConductorComparison

/-! The conductor at a coordinate crossing consists of pairs vanishing at both origins. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
variable [Nontrivial E] [Nontrivial F]

namespace TwoAxes

open HolGerm Third

abbrev regularRing := LocalRing (Crossing.axes E F) 0
abbrev weakRing := WeakLocal (Crossing.axes E F) 0

def onLeft : weakRing E F →+* ℂ :=
  value.comp (Crossing.axisL E F)

def onRight : weakRing E F →+* ℂ :=
  value.comp (Crossing.axisR E F)

theorem matching (x : weakRing E F) :
    x ∈ Set.range (algebraMap (regularRing E F) (weakRing E F)) ↔
      onLeft E F x = onRight E F x := Crossing.regular_iff E F x

theorem separate (a b : ℂ) : ∃ v : weakRing E F, onLeft E F v = a ∧ onRight E F v = b := by
  obtain ⟨v,h⟩ := Crossing.branches_surjective E F
    (ofFun (fun _ => a) analyticAt_const,ofFun (fun _ => b) analyticAt_const)
  refine ⟨v,?_,?_⟩
  · exact (congrArg (fun z => value z.1) h).trans (value_ofFun (fun _ : E => a) analyticAt_const)
  exact (congrArg (fun z => value z.2) h).trans (value_ofFun (fun _ : F => b) analyticAt_const)

theorem upper_values (x : weakRing E F) :
    x ∈ Conductor.upper (regularRing E F) (weakRing E F) ↔
      onLeft E F x = 0 ∧ onRight E F x = 0 := by
  constructor
  · intro h
    have k := (matching E F x).mp (Conductor.upper_range _ _ h)
    obtain ⟨v,hv,tv⟩ := separate E F 1 0
    have t := (matching E F _).mp ((Conductor.upper_iff _ _ _).mp h v)
    rw [map_mul,map_mul,hv,tv,mul_one,mul_zero] at t
    exact ⟨t,k.symm.trans t⟩
  rintro ⟨i,k⟩
  rw [Conductor.upper_iff]
  intro v
  rw [matching,map_mul,map_mul,i,k,zero_mul,zero_mul]

theorem upper_ker :
    Conductor.upper (regularRing E F) (weakRing E F) =
      RingHom.ker (onLeft E F) ⊓ RingHom.ker (onRight E F) :=
  Ideal.ext (upper_values E F)

theorem upper_radical : (Conductor.upper (regularRing E F) (weakRing E F)).IsRadical := by
  intro x h
  obtain ⟨n,t⟩ := h
  rw [upper_values,map_pow,map_pow] at t
  exact (upper_values E F _).mpr ⟨eq_zero_of_pow_eq_zero t.1,eq_zero_of_pow_eq_zero t.2⟩

def atZero : regularRing E F →+* ℂ :=
  (onLeft E F).comp (algebraMap (regularRing E F) (weakRing E F))

theorem lower_ker :
    Conductor.lower (regularRing E F) (weakRing E F) = RingHom.ker (atZero E F) := by
  ext r
  let x := algebraMap (regularRing E F) (weakRing E F) r
  change x ∈ Conductor.upper (regularRing E F) (weakRing E F) ↔ onLeft E F x = 0
  have k := (matching E F x).mp (Set.mem_range_self r)
  rw [upper_values,← k,and_self]

theorem atZero_surjective : Function.Surjective (atZero E F) := by
  intro b
  obtain ⟨v,i,k⟩ := separate E F b b
  obtain ⟨x,hx⟩ := (matching E F v).mpr (i.trans k.symm)
  exact ⟨x,(congrArg (onLeft E F) hx).trans i⟩

theorem lower_maximal : (Conductor.lower (regularRing E F) (weakRing E F)).IsMaximal := by
  rw [lower_ker]
  exact RingHom.ker_isMaximal_of_surjective _ (atZero_surjective E F)

end TwoAxes
end Oka.Grauert.Normalize
