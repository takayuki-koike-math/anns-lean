module

public import Oka.GlobalZerosNil

/-! Sharp exponents independent of the finite tuple of equations, with no dimension bound on the spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B)
variable {J : Type} [Fintype J]

def Uniform (n : ℕ) : Prop :=
  ∀ ⦃J : Type⦄ [Fintype J] (f : J → Coeff S ⊤), vanishingIdeal D f ^ n ≤ ideal f

theorem of_uniform {n : ℕ} (h : Uniform D n) : AllFinite D := by
  let _ := Adic.ring D
  unfold AllFinite
  dsimp only
  intro J _ f
  exact le_antisymm (radical_le D f) (fun x hx =>
    Ideal.mem_radical_iff.mpr ⟨n,h f (Ideal.pow_mem_pow hx n)⟩)

variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (H : IsStein B) (hs : Coherent S (SheafOfModules.unit S))
include b H hs

theorem uniform_iff (n : ℕ) :
    Uniform D n ↔ DiscreteTopology Y ∧ RingHom.ker (D.map ⊤) ^ n = ⊥ := by
  let _ := Adic.ring D
  constructor
  · intro h
    have e := h (single (0 : Coeff S ⊤))
    rw [kernel_eq,single_zero] at e
    exact ⟨((thick_iff D b H hs).mp (of_uniform D h)).1,bot_unique e⟩
  rintro ⟨d,k⟩ J _ f
  have e := powers (zero_ideal D b H hs d f).le n
  rwa [k,sup_bot_eq] at e

include c

theorem universal :
    Principal D ↔ ∃ n : ℕ, Uniform D n := by
  constructor
  · intro h
    obtain ⟨d,k⟩ := (thick_iff D b H hs).mp ((principal_all D b H hs).mp h)
    obtain ⟨n,e⟩ := (nil_iff D c b H hs).mp k
    exact ⟨n,(uniform_iff D b H hs n).mpr ⟨d,e⟩⟩
  rintro ⟨n,h⟩
  exact finite_implies D (of_uniform D h)

theorem criterion :
    Principal D ↔ DiscreteTopology Y ∧ IsNilpotent (RingHom.ker (D.map ⊤)) :=
  (principal_all D b H hs).trans ((thick_iff D b H hs).trans (and_congr_right
    fun _ => nil_iff D c b H hs))
end Oka.Grauert.GlobalZeros
