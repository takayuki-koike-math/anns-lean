module

public import Oka.SharpSection
public import Oka.SharpApproximation

/-! Finite jet closure gives the geometric ideal. Allowing all closed discrete families of jets recovers the algebraic radical itself. -/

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
variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
variable (H : IsStein B) (hs : Coherent S (SheafOfModules.unit S))

include b c H hs
theorem finite_iff (g : Coeff S ⊤) :
    (∀ E : Set Y, E.Finite → Approximable D f E g) ↔ g ∈ vanishingIdeal D f := by
  let _ := Adic.ring D
  refine ⟨fun h => ?_,fun hg _ e => approximate_finite D b f c H hs e g hg⟩
  intro p hp
  obtain ⟨z,hz,e⟩ := h {p} (finite_singleton p) (fun _ => 1)
  let _ := StalkRing.ring D p
  have eq : global S p z - global S p g ∈ maximal D p ^ 1 := e ⟨p,rfl⟩
  rw [pow_one,mem_maximal,map_sub,sub_eq_zero,eval_global,eval_global] at eq
  exact eq.symm.trans ((radical_le D f hz : z ∈ vanishingIdeal D f) p hp)

omit c in
theorem exponent_iff (g : Coeff S ⊤) (hg : g ∈ vanishingIdeal D f) :
    let _ := Adic.ring D
    g ∈ (ideal f).radical ↔ ∃ n : ℕ, ∀ y, exponent D b f g hg y ≤ n := by
  let _ := Adic.ring D
  dsimp only
  refine (uniform_iff D f g H hs).trans ?_
  simp only [exponent_le]

theorem discrete_iff (g : Coeff S ⊤) :
    let _ := Adic.ring D
    (∀ E : Set Y, Remmert.Isolated E → Approximable D f E g) ↔ g ∈ (ideal f).radical := by
  let _ := Adic.ring D
  constructor
  · intro h
    have hg := (finite_iff D b f c H hs g).mp fun E e => h E (finite_isolated e)
    obtain ⟨E,d,k⟩ := detecting_set _ (exponent_upper D b f g hg)
    obtain ⟨n,hn⟩ := (approximation_iff D b f c d H hs g).mp (h E d)
    exact (exponent_iff D b f H hs g hg).mpr
      ⟨n,(k n).mp (fun y => (exponent_le D b f g hg y.val n).mpr (hn y))⟩
  intro hg E _ n
  exact ⟨g,hg,fun _ => by rw [sub_self]; exact Ideal.zero_mem _⟩
end Oka.Grauert.Nullstellensatz
