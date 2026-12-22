module

public import ANNSUedaBridge.FormalDiscJet
public import Oka.CoordinateSequence

/-! # ANNS IV.2.10. The coefficient block of the analytic local ring at the origin -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalDisc

open Oka Oka.HolGerm Oka.Grauert.Coordinate
open FormalPrinciple.Change
variable {σ τ : Type} [Fintype σ] [Fintype τ]

def constants (σ : Type) [Fintype σ] : ℂ →+* GermRing σ where
  toFun b := ofFun (fun _ => b) analyticAt_const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem coord_ideal {l : List σ} (h : ∀ i, i ∈ l) :
    RingHom.ker (value : GermRing σ →+* ℂ) = Ideal.span (range (variableAt (I:=σ))) := by
  rw [← span_all h,ideal,Ideal.ofList]
  congr 1
  exact Set.ext fun y => by
    change y ∈ l.map variableAt ↔ _
    simp only [List.mem_map,h,true_and,mem_range]

abbrev origin (σ : Type) [Fintype σ] : Block σ (GermRing σ) ℂ where
  incl := constants σ
  constant := value
  w := variableAt
  zeroAt i := evaluate [i]
  split _ := rfl
  kernel := coord_ideal (l:=(Finset.univ : Finset σ).toList) (by simp)
  regular i _ _ h := mul_left_cancel₀ (variable_ne_zero i) h
  difference := by
    intro i a
    obtain ⟨b,h⟩ := Oka.Grauert.Coordinate.difference i a
    exact ⟨b,h.trans (mul_comm _ _)⟩
  coefficients i b := rfl
  vanish i := by rw [evaluate_variable,ite_eq_left (List.mem_singleton.mpr rfl)]
  other i j h := by rw [evaluate_variable,ite_eq_right (by simpa using h)]

end FormalDisc
end
end ANNS.ChapterIV.JetTopology
