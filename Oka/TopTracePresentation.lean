module

public import Oka.TopTraceComparison

/-! Top-degree base change for any presentation of the quotient, and the comparison on the complementary open set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TopTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower Stein.Open Locality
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
variable {P Q : Ideals S} (l : Local P)
variable (ht : Adic.AtMost u q p (moduleSupport M))
variable {v : M ⟶ N} (h : Presents d (IdealFamily.pulled u P) v)

include h hf

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem proper : ProperSupport f N := by
  have := h.1
  exact Godement.proper_subset hf (Parameter.epi_support M v)

include a b hM l ht in
theorem at_presentation : At c P (higher u q v) p := by
  let e := h.iso d T (l.pulled u) hM.1
  have a' : TraceIdeal.out u d P M ≫ e.hom = v :=
    commutes d v (h.kills d)
  let w := ((direct u.σ).rightDerived q).map e.hom
  have r : higher u q (TraceIdeal.out u d P M) ≫ w = higher u q v := by
    unfold higher w
    rw [← Functor.map_comp,a']
  exact (at_quotient u q c p d a b hf hM l ht).comp c r
    ⟨ComplexStalk.injective c w p,ComplexStalk.onto c p w⟩

include a b l hM ht c in
theorem presented :
    TraceChange.Reduces u.σ p q (P p) v :=
  (TraceChange.at_iff u q c p hf (proper u d hf h) P v).mpr
    (at_presentation u q c p d a b hf hM l ht h)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
include a b in
theorem outside (hN : N.IsFiniteType) (hp : p ∉ zeros P) :
    At c P (higher u q v) p := by
  have ho : p ∉ moduleSupport (im u.σ N q) := by
    intro hp'
    obtain ⟨x,hx,rfl⟩ := support_direct u.σ (proper u d hf h) q hp'
    exact hp ((zeros_pulled u P a b).le (h.support d hN hx))
  let _ := StalkModule.structureAt c (Parameter.image u M q) p
  have j : P p = ⊤ := not_ne_iff.mp hp
  constructor
  · exact fun x => ⟨0,(map_zero _).trans (germ_zero c ho x).symm⟩
  · intro x
    rw [part_top c _ j]
    exact ⟨fun _ => Submodule.mem_top,fun _ => germ_zero c ho _⟩
end Oka.Grauert.TopTrace
