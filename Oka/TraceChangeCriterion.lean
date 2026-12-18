module

public import Oka.TraceChangeStalk

/-! The local flat base-change criterion and its converse for the maximal ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase ProperBase IdealFamily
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
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
include hf in
theorem proper_epi (v : M ⟶ N) [Epi v] : ProperSupport f N :=
  Godement.proper_subset hf (Parameter.epi_support M v)

include a b hf hM hr

theorem reduces (hN : Coherent R N) (l : Local P) (h : Presents d (IdealFamily.pulled u P) v)
    (flat : p ∈ zeros P → FlatAlong u M p d)
    (surj : p ∈ zeros P → Function.Surjective (FlatFamily.beta u M c a b q p)) :
    Reduces u.σ p q (P p) v := by
  have := h.1
  exact (at_iff u q c p hf (proper_epi hf v) P v).mpr
    (local_at u q c p d a b hf hM hr hN l h flat surj)

theorem iff_maximal (k : FlatAlong u M p d) (hN : Coherent R N)
    (l : Local P) (h : Presents d (IdealFamily.pulled u P) v) (j : P p = maximal D p) :
    Function.Surjective (rightMap f p v q) ↔
      Function.Surjective (FlatFamily.beta u M c a b q p) := by
  have := h.1
  exact (surjective u.σ p q v hf (proper_epi hf v) c).trans
    (local_maximal u q c p d a b hf hM hr k hN l h j)

include c in
theorem iff_reduces (k : FlatAlong u M p d) (hN : Coherent R N)
    (l : Local P) (h : Presents d (IdealFamily.pulled u P) v) (j : P p = maximal D p) :
    Reduces u.σ p q (maximal D p) v ↔ Function.Surjective (rightMap f p v q) := by
  refine ⟨fun t => t.1,fun t => ?_⟩
  rw [← j]
  exact reduces u q c p d a b hf hM hr hN l h (fun _ => k)
    (fun _ => (iff_maximal u q c p d a b hf hM hr k hN l h j).mp t)
end Oka.Grauert.TraceChange
