module

public import Oka.NormalizeAxesConductor

/-! The conductor square of a crossing on residues is the diagonal inclusion in a product of two fields. -/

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

def values : weakRing E F →+* ℂ × ℂ := (onLeft E F).prod (onRight E F)

theorem values_onto : Function.Surjective (values E F) := by
  rintro ⟨a,b⟩
  obtain ⟨x,h,k⟩ := separate E F a b
  exact ⟨x,Prod.ext h k⟩

theorem values_ker :
    Conductor.upper (regularRing E F) (weakRing E F) = RingHom.ker (values E F) := by
  ext x
  rw [upper_values,RingHom.mem_ker]
  exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

def pair :
    (weakRing E F ⧸ Conductor.upper (regularRing E F) (weakRing E F)) ≃+* ℂ × ℂ :=
  (Ideal.quotEquivOfEq (values_ker E F)).trans (RingHom.quotientKerEquivOfSurjective (values_onto E F))

def scalar :
    (regularRing E F ⧸ Conductor.lower (regularRing E F) (weakRing E F)) ≃+* ℂ :=
  (Ideal.quotEquivOfEq (lower_ker E F)).trans
    (RingHom.quotientKerEquivOfSurjective (atZero_surjective E F))

theorem pair_mk (x : weakRing E F) : pair E F (Ideal.Quotient.mk _ x) = values E F x := rfl

theorem scalar_mk (x : regularRing E F) : scalar E F (Ideal.Quotient.mk _ x) = atZero E F x := rfl

theorem diagonal (b : regularRing E F ⧸ Conductor.lower (regularRing E F) (weakRing E F)) :
    pair E F (Conductor.residue (regularRing E F) (weakRing E F) b) =
      (scalar E F b,scalar E F b) := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Conductor.residue_mk,pair_mk,scalar_mk]
  exact Prod.ext rfl ((matching E F _).mp (Set.mem_range_self r)).symm

theorem correction (x : weakRing E F) :
    ∃! b : ℂ, ∃ v : weakRing E F, values E F v = (b,0) ∧
      x - v ∈ Set.range (algebraMap (regularRing E F) (weakRing E F)) := by
  let d := onLeft E F x - onRight E F x
  obtain ⟨v,h,k⟩ := separate E F d 0
  refine ⟨d,⟨v,Prod.ext h k,?_⟩,?_⟩
  · rw [matching,map_sub,map_sub,h,k,sub_zero]
    exact sub_sub_cancel _ _
  rintro b ⟨w,t,i⟩
  have l : onLeft E F w = b := congrArg Prod.fst t
  have r : onRight E F w = 0 := congrArg Prod.snd t
  rw [matching,map_sub,map_sub,l,r,sub_zero] at i
  unfold d
  rw [← i,sub_sub_cancel]

end TwoAxes
end Oka.Grauert.Normalize
