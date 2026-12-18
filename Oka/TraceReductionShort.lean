module

public import Oka.TraceReductionExact

/-! Criterion for short exactness, and preservation under flatness along the zero set. -/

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

variable (k : ∀ x, f x ∈ zeros P → FlatOver u C.X₃ d x)

theorem mono_iff :
    Mono (row u d l C).f ↔ ∀ x, ∀ y : G d C.X₁ x,
      morph d x C.f y ∈ part d (IdealFamily.pulled u P) C.X₂ x →
        y ∈ part d (IdealFamily.pulled u P) C.X₁ x := by
  rw [ClosedChange.mono_iff d]
  have a := TraceIdeal.presents d C.X₁ (l.pulled u)
  have b := TraceIdeal.presents d C.X₂ (l.pulled u)
  constructor
  · intro j x y hy
    apply (a.2 x y).mp
    apply j x
    exact (at_stalk u d l C.f x y).trans (((b.2 x _).mpr hy).trans (map_zero _).symm)
  intro j x
  rw [injective_iff_map_eq_zero]
  intro z
  obtain ⟨y,rfl⟩ := ComplexStalk.onto d x (TraceIdeal.out u d P C.X₁) z
  intro t
  exact (a.2 x y).mpr (j x y ((b.2 x _).mp ((at_stalk u d l C.f x y).symm.trans t)))

include h k
theorem short : (row u d l C).ShortExact where
  mono_f := (mono_iff u d l (C := C)).mpr fun x => reflect_on u d h x (k x)
  exact := exact u d h l
  epi_g := epi u d h l

theorem powers (n : ℕ) : (row u d (l.pow D n) C).ShortExact := by
  apply short u d h
  intro x hx
  apply k x
  intro e
  apply hx
  let _ := StalkRing.ring D (f x)
  change P (f x) ^ n = ⊤
  rw [e,← Ideal.one_eq_top,one_pow,Ideal.one_eq_top]
end Oka.Grauert.TraceReduction
