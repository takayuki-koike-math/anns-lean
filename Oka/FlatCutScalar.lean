module

public import Oka.FlatGermTerms

/-! One quotient by a section on the cochain stalks, without requiring it to be a non-zero-divisor. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable (d : ℂ →+* Coeff R ⊤) {L : SheafOfModules.{0} R} {x : X} {m : ℕ}
variable (p) (r : GoodCover R B f Ω l) (b : Atlas B)
variable (hM : Coherent R M) {s : List (Coeff S ⊤)}
include r b hM

theorem GoodCover.scaled (z : Coeff S ⊤) (j : ℕ) :
    Function.Exact (scale D c (term u Ω l M j) p z)
      (push u c Ω l p (proj u M z) j) := by
  have e : scale D c (term u Ω l M j) p z =
      push u c Ω l p (times T M (pull u.σ ⊤ z)) j := by
    apply LinearMap.ext
    intro x
    exact ((scalar_push u c Ω l p z j x).trans (global_act c _ p D z x)).symm
  rw [e]
  exact r.coker_exact u p c b _ hM hM j

theorem GoodCover.lift_multiples (z : Coeff S ⊤) (j : ℕ)
    {x : G c (term u Ω l (fibre u M z) j) p}
    (h : x ∈ multiples D c p _ s) :
    ∃ y ∈ multiples D c p (term u Ω l M j) s,
      push u c Ω l p (proj u M z) j y = x := by
  let e := CoverComplex.component u.σ Ω l (proj u M z) j
  have ht : Function.Surjective (morph c p e) :=
    r.epi u p c b (proj u M z) hM (fibre_coherent u M z hM) j
  have a : (morph c p (𝟙 (term u Ω l (fibre u M z) j))).range ≤ (morph c p e).range := by
    rw [LinearMap.range_eq_top.mpr ht]
    exact le_top
  obtain ⟨y,hy,he⟩ := Adic.lift_multiples D c p _ _ a h
  exact ⟨y,hy,he.trans (ComplexStalk.id c x)⟩
end Oka.Grauert.Perfect
