module

public import Oka.SaturationTests
public import Oka.SaturationSupport
public import Oka.LeraySupport

/-! For a map proper on the coefficient support, Noetherianity of cohomology over the base functions is equivalent to finite support of its higher direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre FormalLifts
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)

variable (hs : Coherent S (SheafOfModules.unit S))
include c a b H hf hM hs

theorem classes_noetherian :
    let _ := over u q M
    IsNoetherian (Coeff S ⊤) ((under M).H q) ↔ (moduleSupport (Parameter.image u M q)).Finite := by
  let _ := over u q M
  exact (leray u q a b H hf hM).isNoetherian_iff.trans
    (noetherian_iff D c b H (grauert_on_support u a b hf hM q) hs)

theorem classes_dimension (hc : (D.map ⊤).comp c = b.scalars) :
    let _ := over u q M
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    IsNoetherian (Coeff S ⊤) ((under M).H q) ↔ FiniteDimensional ℂ ((under M).H q) :=
  (classes_noetherian u q c a b H hf hM hs).trans
    (Leray.finite_iff q u a b H hf hM c hc).symm

theorem classes_top :
    let _ := over u q M
    (∃ G : Set ((under M).H q), G.Countable ∧
      Submodule.span (Coeff S ⊤) G = ⊤) ↔ Module.Finite (Coeff S ⊤) ((under M).H q) := by
  let _ := over u q M
  let e := leray u q a b H hf hM
  constructor
  · rintro ⟨G,g,t⟩
    have ht : CountablyGenerated (M := Parameter.image u M q) ⊤ := by
      refine ⟨e.toLinearMap '' G,g.image _,?_⟩
      rw [← Submodule.map_span (f := e.toLinearMap),t,← LinearMap.range_eq_map]
      exact LinearMap.range_eq_top.mpr e.surjective
    have m : Saturated (M := Parameter.image u M q) ⊤ := eq_top_iff.mpr (unit _)
    have := Module.Finite.of_fg_top ((countable_iff D c ⊤ b
      (grauert_on_support u a b hf hM q) H hs ht).mp m)
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  intro k
  obtain ⟨G,g,t⟩ := Submodule.fg_def.mp (Module.Finite.fg_top
    (R := Coeff S ⊤) (M := (under M).H q))
  exact ⟨G,g.countable,t⟩
end Oka.Grauert.Saturation
