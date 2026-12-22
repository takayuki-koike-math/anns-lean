module

public import ANNSUedaBridge.FormalCylinderLocal

/-! # ANNS IV.2.10. Persistence of finite order along the zero section -/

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

variable {X : Type} [TopologicalSpace X] {B : X → E d} {x : X}

abbrev normal (d r : ℕ) : Ideal (G (d+r)) := (block d r).ideal

def localIdeal (B : X → E d) (x : X) (r : ℕ) : Ideal (regular (along B r) x) :=
  Ideal.span (range (variableFamily B x))

theorem read_ideal (B : X → E d) (x z : X) (r n : ℕ) :
    ((localIdeal B x r)^n).map (read (along B r) x z) = (normal d r)^n := by
  rw [Ideal.map_pow,localIdeal,Ideal.map_span,← Set.range_comp]
  rfl

/-- An equality modulo the n-th power at one center persists on a
neighborhood. Only the finite ideal power is moved to nearby centers. -/
theorem near_ideal (hB : Continuous B) (a : regular (along B r) x)
    (h : read (along B r) x x a ∈ normal d r ^ n) :
    ∀ᶠ z in 𝓝 x, read (along B r) x z a ∈ normal d r ^ n := by
  rw [← read_ideal B x x r n,
    Ideal.mem_map_iff_of_surjective _ (read_surjective (along_continuous hB r) x)] at h
  obtain ⟨b,hb,e⟩ := h
  filter_upwards [near_read (along_continuous hB r) e] with z eq
  rw [← eq,← read_ideal B x z r n]
  exact Ideal.mem_map_of_mem _ hb

abbrev cut (r n : ℕ) (a : regular (along B r) x) (z : X) :=
  Tower.take (normal d r) n (read (along B r) x z a)

theorem near_cut (hB : Continuous B) {a b : regular (along B r) x}
    (h : cut r n a x = cut r n b x) :
    ∀ᶠ z in 𝓝 x, cut r n a z = cut r n b z := by
  have t : read (along B r) x x (a-b) ∈ (normal d r)^(n+1) := by
    rw [map_sub]
    exact Ideal.Quotient.eq.mp h
  filter_upwards [near_ideal hB _ t] with z hz
  rw [map_sub] at hz
  exact Ideal.Quotient.eq.mpr hz

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
