module

public import Oka.ClosedClassesPreimage
public import Oka.ClosedClassesQuotient

/-! The quotient on cohomology identifies with the cohomology of the closed inverse image equipped with the quotient coefficients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {l m : List (Coeff S ⊤)} {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (a : Atlas A) in
include a in
theorem over_zeros (l : List (Coeff S ⊤)) (j : ∀ p, Vanishes D l p → p ∈ E) :
    moduleSupport (Q u M l) ⊆ f ⁻¹' E := by
  intro x hx
  apply j
  intro z hz
  rw [← value_pull u]
  exact killed_off a (cut_killed T M (List.mem_map_of_mem (f := pull u.σ ⊤) hz)) x hx

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (H : IsStein B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))
variable (l : List (Coeff S ⊤))
include a b H hf hM
variable (k : ∀ p, Vanishes D l p → FlatAlong u M p d)
variable (t : ∀ p, Vanishes D l p → Function.Surjective (FlatFamily.beta u M c a b q p))
include k t hr

def quotientOn (e : IsClosed E) (j : ∀ p, Vanishes D l p → p ∈ E) :
    let _ := over u q M
    let _ := baseModule u q E (Q u M l)
    ((under M).H q ⧸ multiples u q M l) ≃ₗ[Coeff S ⊤] onPreimage f E (Q u M l) q := by
  let _ := over u q M
  let _ := over u q (Q u M l)
  let _ := baseModule u q E (Q u M l)
  exact (quotient u q c d a b H hf hM hr l k t).trans
    (excision u q e (over_zeros u a l j))

theorem extend (e : IsClosed E) (j : ∀ p, Vanishes D l p → p ∈ E)
    (z : onPreimage f E (Q u M l) q) :
    ∃ x : (under M).H q, excision u q e (over_zeros u a l j)
      (Sheaf.H.map (Canonical.mapAb (out u M l)) q x) = z := by
  obtain ⟨y,rfl⟩ := (excision u q e (over_zeros u (M := M) a l j)).surjective z
  obtain ⟨x,rfl⟩ := (exact u q c d a b H hf hM hr l k t).1 y
  exact ⟨x,rfl⟩
end Oka.Grauert.ClosedChange

