module

public import ANNS.ChapterIII.BlowupPoints

/-! # ANNS III.2.15. The lifted coordinate neighborhood of a point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas
open scoped LinearAlgebra.Projectivization

namespace PointBlowup

variable {A : Atlas X} {p : X}

namespace Center

variable (c : Center A p n)

open Tautological

def toLocal : Points p n → Model n
  | .above l => zeroSection (basis n) l
  | .outside x _ => if h : c.e x = 0 then zeroSection (basis n) (reference n)
                    else lift (basis n) (c.e x) h

def ofLocal (w : Model n) : Points p n :=
  place p (c.e.symm (beta (basis n) w)) (line (basis n) w)

theorem beta_toLocal (z : Points p n) : beta (basis n) (c.toLocal z) = c.e (base z) := by
  cases z with
  | above l => exact c.zero.symm
  | outside x hx =>
    by_cases h : c.e x = 0
    · rw [toLocal,dite_eq_left h,base,h]
      rfl
    · rw [toLocal,dite_eq_right h]
      rfl

theorem base_ofLocal (w : Model n) : base (c.ofLocal w) = c.e.symm (beta (basis n) w) :=
  base_place _ _

theorem ofLocal_zero (l : Direction n) :
    c.ofLocal (zeroSection (basis n) l) = .above l := by
  change place p (c.e.symm 0) l = _
  simp [place,c.origin]

theorem of_to {z : Points p n} (hz : base z ∈ c.e.source) :
    c.ofLocal (c.toLocal z) = z := by
  have he : base (c.ofLocal (c.toLocal z)) = base z := by
    rw [c.base_ofLocal,c.beta_toLocal,c.e.left_inv hz]
  by_cases h : base z = p
  · obtain ⟨l,rfl⟩ := fiber z h
    exact c.ofLocal_zero l
  exact (away_inj h he.symm).symm

theorem to_of {w : Model n} (hw : beta (basis n) w ∈ c.e.target) :
    c.toLocal (c.ofLocal w) = w := by
  have he : beta (basis n) (c.toLocal (c.ofLocal w)) = beta (basis n) w := by
    rw [c.beta_toLocal,c.base_ofLocal,c.e.right_inv hw]
  by_cases h : beta (basis n) w = 0
  · obtain ⟨l,rfl⟩ : w ∈ Set.range (zeroSection (basis n)) := by
      rw [← fiber_zero]; exact h
    rw [c.ofLocal_zero]
    rfl
  exact injective_off (basis n) (show beta (basis n) _ ≠ 0 by rwa [he]) h he

def inside : PartialEquiv (Points p n) (Model n) where
  toFun := c.toLocal
  invFun := c.ofLocal
  source := base ⁻¹' c.e.source
  target := beta (basis n) ⁻¹' c.e.target
  map_source' z h := by rw [mem_preimage,c.beta_toLocal]; exact c.e.map_source h
  map_target' w h := by rw [mem_preimage,c.base_ofLocal]; exact c.e.map_target h
  left_inv' _ h := c.of_to h
  right_inv' _ h := c.to_of h

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
