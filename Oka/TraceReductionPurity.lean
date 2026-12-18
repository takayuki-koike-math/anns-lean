module

public import Oka.TraceReductionStalk

/-! A flat right term reflects ideal multiples through the first map on a stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceReduction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily RegularSequence StalkModule StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {C C' : ShortComplex (SheafOfModules.{0} R)} (h : C.ShortExact) (l : Local P) (x : X)

include h

theorem reflect (P : Ideals S) (k : FlatOver u C.X₃ d x)
    (y : G d C.X₁ x) (hy : morph d x C.f y ∈ part d (IdealFamily.pulled u P) C.X₂ x) :
    y ∈ part d (IdealFamily.pulled u P) C.X₁ x := by
  let _ := StalkRing.ring D (f x)
  let _ := base u d x C.X₁
  let _ := base u d x C.X₂
  let _ := base u d x C.X₃
  have : Module.Flat (stalk S (f x)) (G d C.X₃ x) := k
  have := h.mono_f
  have := h.epi_g
  have t := Perfect.pure_of_flat (atBase u d x C.f) (atBase u d x C.g)
    (ComplexStalk.injective d C.f x) (ComplexStalk.onto d x C.g)
    (ComplexStalk.exact d x h.exact) (stalk S (f x) ⧸ P (f x))
  exact (mem u d x P y).mpr
    (Perfect.reflect_multiple (atBase u d x C.f) t ((mem u d x P _).mp hy))

theorem reflect_on (k : f x ∈ zeros P → FlatOver u C.X₃ d x)
    (y : G d C.X₁ x) (hy : morph d x C.f y ∈ part d (IdealFamily.pulled u P) C.X₂ x) :
    y ∈ part d (IdealFamily.pulled u P) C.X₁ x := by
  by_cases e : P (f x) = ⊤
  · have r : IdealFamily.pulled u P x = ⊤ := by rw [IdealFamily.pulled,e,Ideal.map_top]
    let _ := structureAt d C.X₁ x
    rw [part_top d _ r]
    exact Submodule.mem_top
  exact reflect u d h x P (k e) y hy
end Oka.Grauert.TraceReduction
