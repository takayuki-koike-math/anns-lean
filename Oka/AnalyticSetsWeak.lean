module

public import Oka.AnalyticSetsRadical

/-! The weak Nullstellensatz characterises saturation at the unit ideal. Multiplication in the section ring yields the ordinary union formula. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤) {E F Z L : Set Y} {T : Type}
variable (I J : Ideal (Coeff S ⊤)) (g : Coeff S ⊤)

theorem top_iff : zeroIdeal D E = ⊤ ↔ E = ∅ := by
  rw [Ideal.eq_top_iff_one,Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h p hp
    have e := h p hp
    simp [Parameter.value,Functions.val] at e
  exact fun h p hp => (h p hp).elim

theorem zero_top : zeros D (⊤ : Ideal (Coeff S ⊤)) = ∅ :=
  (top_iff D).mp (top_le_iff.mp (le_vanishing D ⊤))

theorem zeros_mul : zeros D (I * J) = zeros D I ∪ zeros D J := by
  let _ := Adic.ring D
  refine Set.Subset.antisymm ?_ (union_subset (opposite D Ideal.mul_le_left)
    (opposite D Ideal.mul_le_right))
  intro p h
  by_cases hp : p ∈ zeros D I
  · exact Or.inl hp
  rw [in_zeros] at hp
  push Not at hp
  obtain ⟨f,hf,a⟩ := hp
  apply Or.inr
  apply (in_zeros D J p).mpr
  intro g hg
  have e := (in_zeros D _ p).mp h _ (Ideal.mul_mem_mul hf hg)
  unfold Parameter.value Functions.val at e
  rw [map_mul,map_mul] at e
  exact (mul_eq_zero.mp e).resolve_left a

variable (hs : Coherent S (SheafOfModules.unit S))
include b c hs in
theorem weak : sat I = ⊤ ↔ zeros D I = ∅ := by
  constructor
  · intro h
    rw [← zeros_sat D b c I hs,h,zero_top]
  intro h
  rw [Ideal.eq_top_iff_one,mem_sat D b c I _ hs]
  intro p
  rw [ext_eq,away D b _ _ (show p ∉ zeros D I by rw [h]; exact notMem_empty _)]
  trivial
end Oka.Grauert.AnalyticSets
