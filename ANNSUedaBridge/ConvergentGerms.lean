module

public import ANNSUedaBridge.PowerGermInjective
public import ANNS.ChapterIII.FiberInfiniteFunctions

/-! # ANNS IV.1.44. Continuous injection of convergent series into formal series. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
open Laurent Kazama
namespace LinearTube
namespace PowerGerm
variable {A D T : Opens ℂ} {m i j : ℕ} (hm : 0 < m)

def read (n i : ℕ) : (discs hm).E i →ₗ[ℂ] ℂ := (coeff (isRadial hm i) n).toLinearMap

theorem read_move (n i j : ℕ) (l : i ≤ j) (f : (discs hm).E i) :
    read hm n j ((discs hm).move i j l f) = read hm n i f :=
  coeff_restrict (isRadial hm i) (isRadial hm j) (decreasing hm l) n f

def coefficient (n : ℕ) : O hm →L[ℂ] ℂ where
  toLinearMap := (discs hm).descend (read hm n) (read_move hm n)
  cont := (discs hm).continuous_descend (read hm n)
    (fun i => (coeff (isRadial hm i) n).continuous) (read_move hm n)

theorem coefficient_apply (n i : ℕ) (f : Space (ball hm i)) :
    coefficient hm n (ofDisc hm i f) = coeff (isRadial hm i) n f :=
  (discs hm).descend_apply (read hm n) (read_move hm n) i f

/-- Map into formal coefficients with their product topology. -/
def formal : O hm →L[ℂ] (ℕ → ℂ) := ContinuousLinearMap.pi (coefficient hm)

theorem formal_apply (i : ℕ) (f : Space (ball hm i)) (n : ℕ) :
    formal hm (ofDisc hm i f) n =
      expand (ball hm i) (extend (values (ball hm i) f)) n :=
  (coefficient_apply hm n i f).trans (coeff_apply _ _ _)

theorem injective : Injective (formal hm) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨i,f,rfl⟩ := (discs hm).represents x
  have e : f = (0 : Space (ball hm i)) := by
    apply determined (isRadial hm i) (nonempty hm i)
    intro n
    rw [map_zero,← coefficient_apply]
    exact congrFun hx n
  rw [e,map_zero]

theorem separated : T2Space (O hm) :=
  T2Space.of_injective_continuous (injective hm) (formal hm).continuous

theorem infinite : ¬ FiniteDimensional ℂ (O hm) :=
  fun _ => (power_infinite (radial 0) hm) (FiniteDimensional.of_injective
    (ofDisc hm 0) (ofDisc_injective hm 0))

end PowerGerm
end LinearTube
end
end ANNS.ChapterIV.JetTopology
