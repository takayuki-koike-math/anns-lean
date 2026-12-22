module

public import ANNSUedaBridge.FormalCylinderSplit

/-! # ANNS IV.2.10. Normal coordinates with holomorphic coefficients -/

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
namespace FormalCylinder

open Oka Oka.HolGerm Oka.Grauert.Coordinate
open FormalDisc FormalPrinciple.Change Tower
variable {d r n m l : ℕ}

abbrev includeBase (d r : ℕ) := substitute (base d r)
abbrev restrictAxis (d r : ℕ) := substitute (axis d r)
abbrev coord (d r : ℕ) (i : Fin r) : G (d+r) := variableAt (Fin.natAdd d i)

theorem split (a : G d) : restrictAxis d r (includeBase d r a) = a := by
  obtain ⟨f,h,rfl⟩ := Oka.Grauert.Coordinate.repr a
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun z => congrArg f (base_axis z)

theorem projected (a : G (d+r)) :
    evaluate (tailList d r) a = includeBase d r (restrictAxis d r a) := by
  obtain ⟨f,h,rfl⟩ := Oka.Grauert.Coordinate.repr a
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun z => congrArg f (erase_tail z)

theorem fixed (i : Fin r) (a : G d) :
    evaluate [Fin.natAdd d i] (includeBase d r a) = includeBase d r a := by
  obtain ⟨f,h,rfl⟩ := Oka.Grauert.Coordinate.repr a
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun z => congrArg f (erase_on_axis i z)

theorem gens (d r : ℕ) :
    ideal (tailList d r) = Ideal.span (range (coord d r)) := by
  rw [ideal,Ideal.ofList]
  apply congrArg Ideal.span
  ext a
  change a ∈ (tailList d r).map variableAt ↔ _
  rw [List.mem_map]
  simp only [mem_tailList,mem_range]
  exact ⟨by rintro ⟨_,⟨i,rfl⟩,h⟩; exact ⟨i,h⟩,by
    rintro ⟨i,h⟩; exact ⟨_,⟨i,rfl⟩,h⟩⟩

theorem normal_kernel (d r : ℕ) :
    RingHom.ker (restrictAxis d r) = Ideal.span (range (coord d r)) := by
  rw [← gens,← Oka.Grauert.Coordinate.kernel]
  ext a
  rw [RingHom.mem_ker,RingHom.mem_ker,projected]
  exact ⟨fun h => (congrArg (includeBase d r) h).trans (map_zero _),
    fun h => (split _).symm.trans ((congrArg (restrictAxis d r) h).trans (map_zero _))⟩

abbrev block (d r : ℕ) : Block (Fin r) (G (d+r)) (G d) where
  incl := includeBase d r
  constant := restrictAxis d r
  w := coord d r
  zeroAt i := evaluate [Fin.natAdd d i]
  split := split
  kernel := normal_kernel d r
  regular i _ _ h := mul_left_cancel₀ (variable_ne_zero (Fin.natAdd d i)) h
  difference i a := by
    obtain ⟨b,h⟩ := Oka.Grauert.Coordinate.difference (Fin.natAdd d i) a
    exact ⟨b,h.trans (mul_comm _ _)⟩
  coefficients := fixed
  vanish i := by rw [coord,evaluate_variable,ite_eq_left (by simp)]
  other i j h := by
    rw [coord,evaluate_variable,ite_eq_right]
    simpa using h

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
