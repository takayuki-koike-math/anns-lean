module

public import Oka.NullIndex

/-! Cartan A identifies the ideal generated in each stalk by globally vanishing sections with the radical of the given local ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable (f : J → Coeff S ⊤)

def zeroIdeal (Z : Set Y) : Ideal (Coeff S ⊤) where
  carrier := {g | ∀ y ∈ Z, Parameter.value D g y = 0}
  zero_mem' := fun _ _ => by simp [Parameter.value,Functions.val]
  add_mem' := by
    intro a g ha hg y hy
    unfold Parameter.value Functions.val
    rw [map_add,map_add]
    exact (congrArg₂ (· + ·) (ha y hy) (hg y hy)).trans (zero_add _)
  smul_mem' := by
    intro a g hg y hy
    change Parameter.value D (a*g) y = 0
    unfold Parameter.value Functions.val
    rw [map_mul,map_mul]
    exact (congrArg (Parameter.value D a y * ·) (hg y hy)).trans (mul_zero _)

abbrev vanishingIdeal := zeroIdeal D (zeroSet D f)

omit [Fintype J] in
theorem vanishes_iff (g : Coeff S ⊤) :
    g ∈ vanishingIdeal D f ↔ VanishesOn D f g := (zeroSet_iff _ _ _).symm

omit [Fintype J] in
theorem germ_ideal (p : Y) : Ideal.map (global S p) (ideal f) = idealAt f p := by
  rw [ideal,Ideal.map_span,← Set.range_comp]
  rfl

include b in
theorem germ_zero_le (p : Y) :
    Ideal.map (global S p) (vanishingIdeal D f) ≤ radicalAt D f p := by
  rw [Ideal.map_le_iff_le_comap]
  intro g hg
  exact member D b trivial f g ((vanishes_iff D f g).mp hg)

variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
variable (H : IsStein B) (hs : Coherent S (SheafOfModules.unit S))
include b H hs
theorem stalk_radical (p : Y) :
    Ideal.map (global S p) (vanishingIdeal D f) = radicalAt D f p := by
  refine le_antisymm (germ_zero_le D b f p) ?_
  obtain ⟨I,fi,t,U,i,h⟩ := D.compact_theoremA H (coherent D b hs (analytic D f))
    (isCompact_singleton (x := p))
  have hp := i (mem_singleton p)
  rw [← generators D b f _ h hp]
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change germ S hp (ρ S le_top (t j).val) ∈ _
  rw [StalkRing.restrict]
  exact Ideal.mem_map_of_mem (global S p) (show (t j).val ∈ vanishingIdeal D f from
    fun y hy => eval D (t j) ⟨y,trivial⟩ hy)
end Oka.Grauert.Nullstellensatz
