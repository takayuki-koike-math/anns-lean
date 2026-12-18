module

public import Oka.TraceReductionRow

/-! Right exactness of reduction holds without flatness. -/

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

include d in
theorem exact_of_stalk (C : ShortComplex (SheafOfModules.{0} R))
    (t : ∀ x, Function.Exact (morph d x C.f) (morph d x C.g)) : C.Exact := by
  rw [Transfer.exact_iff]
  intro U y hy
  apply (FormalLifts.germs d C.f y).mpr
  intro x hx
  exact (t x _).mp (by rw [morph_germ,hy,ComplexStalk.at_zero])

include h
theorem epi : Epi (row u d l C).g :=
  let _ := h.epi_g
  TraceTower.epi u d C.g l le_rfl

theorem exact : (row u d l C).Exact := by
  apply exact_of_stalk d
  intro x y
  constructor
  · obtain ⟨s,rfl⟩ := ComplexStalk.onto d x (TraceIdeal.out u d P C.X₂) y
    change morph d x (arrow u d l C.g) _ = 0 → _
    rw [at_stalk]
    intro t
    have k := TraceIdeal.presents d C.X₃ (l.pulled u)
    have := h.epi_g
    obtain ⟨z,hz,e⟩ := part_onto d C.g x _ ((k.2 x _).mp t)
    have g : morph d x C.g (s-z) = 0 := by rw [map_sub,e,sub_self]
    obtain ⟨w,hw⟩ := (ComplexStalk.exact d x h.exact _).mp g
    refine ⟨morph d x (TraceIdeal.out u d P C.X₁) w,?_⟩
    have a : morph d x (TraceIdeal.out u d P C.X₂) z = 0 :=
      ((TraceIdeal.presents d C.X₂ (l.pulled u)).2 x z).mpr hz
    exact (at_stalk u d l C.f x w).trans (by rw [hw,map_sub,a,sub_zero])
  rintro ⟨s,rfl⟩
  exact zero_morph d (row u d l C).zero s
end Oka.Grauert.TraceReduction
