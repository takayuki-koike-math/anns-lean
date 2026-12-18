module

public import Oka.JetInterpolationCoherent
public import Oka.GenerationSections

/-! Simultaneous prescription of stalk classes at a closed discrete set on a Stein base, including arbitrary point-dependent orders and conditions between the components. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkRing StalkModule Stein.Thickening LocalRank
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {K L E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type} [Fintype I] [Fintype J]
variable (P : ∀ y, Part c M y) (d : Remmert.Isolated E) (e : ∀ y ∉ E, P y = ⊤)
variable (b : Atlas B) (hM : Coherent S M) (hP : Bounded D c P)
variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y] (H : IsStein B)

abbrev atPoint (M : SheafOfModules.{0} S) (p : Y) (s : Sec M ⊤) : G c M p :=
  ComplexStalk.germ c M (p := p) trivial s

include d e b hM hP H

theorem prescribe (v : ∀ y : E, G c M y.val) :
    ∃ s : Sec M ⊤, ∀ y : E, atPoint c M y.val s - v y ∈ P y.val := by
  let j := reduce c P
  let u : ∀ y : E, G c (result c P) y.val := fun y => morph c y.val j (v y)
  obtain ⟨t,ht⟩ := Exceptional.eval_surjective c (support c P d e) d u
  obtain ⟨s,rfl⟩ := (Generation.epi_iff j D H hM
    (result_coherent D c P d e b hM hP)).mp inferInstance t
  refine ⟨s,fun y => ?_⟩
  apply (kernel_iff c P d e _).mp
  rw [map_sub,atPoint,morph_germ,sub_eq_zero]
  exact congrFun ht y

omit d e hP in
theorem jets (d : Remmert.Isolated E) (n : E → ℕ) (v : ∀ y : E, G c M y.val) :
    ∃ s : Sec M ⊤, ∀ y : E,
      atPoint c M y.val s - v y ∈ power D c M y.val (n y) := by
  let L (y : Y) : Part c M y := if h : y ∈ E then power D c M y (n ⟨y,h⟩) else ⊤
  have he (y : Y) (h : y ∉ E) : L y = ⊤ := dite_eq_right h
  have hp : Bounded D c L := by
    intro y
    by_cases h : y ∈ E
    · exact ⟨n ⟨y,h⟩,by rw [show L y = _ from dite_eq_left h]⟩
    exact ⟨0,by rw [he y h]; exact le_top⟩
  obtain ⟨s,hs⟩ := prescribe D c L d he b hM hp H v
  refine ⟨s,fun y => ?_⟩
  have hy := hs y
  rw [show L y.val = _ from dite_eq_left y.property] at hy
  exact hy
end Oka.Grauert.JetInterpolation
