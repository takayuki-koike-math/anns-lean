module

public import Oka.FibreInterpolationUniversal

/-! Simultaneous interpolation in all degrees detects precisely the locus of local freeness of all higher direct images. Failure in a degree requires two adjacent nonzero closed fibre groups. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower RegularSequence TraceInterpolation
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
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B) (hs : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)
variable (r : Remmert.Isolated E) (A' : E → Ideals S)
variable (hA : ∀ y : E, Locality.AtPoint D y.val (A' y y.val))
variable (lA : ∀ y : E, Local (A' y)) (n : E → ℕ)
variable (hr : Coherent S (SheafOfModules.unit S)) (k : ∀ y ∈ E, FlatAlong u M y d)

include c a b hs hf hM r hr k

theorem regular :
    (∀ i, Function.Surjective (family u i d M E)) ↔
      ∀ y ∈ E, y ∉ ImageRank.singular u M := by
  constructor
  · intro h y hy
    exact (TraceChange.simultaneous u c y d a b hf hM hr (k y hy)).mpr
      fun i => (onto u i c d a b hs hf hM r).mp (h i) y hy
  intro h i
  exact (onto u i c d a b hs hf hM r).mpr fun y hy =>
    (TraceChange.simultaneous u c y d a b hf hM hr (k y hy)).mp (h y hy) i

theorem regular_iff :
    (∀ i, Universal u i d M E) ↔ ∀ y ∈ E, y ∉ ImageRank.singular u M :=
  (forall_congr' fun i => universal_iff u i c d a b hs hf hM r hr k).trans
    (regular u c d a b hs hf hM r hr k)

theorem failure (t : ¬ Universal u q d M E) :
    ∃ y ∈ E, Nontrivial (target f y (closedCoefficients u d {y} M) q) ∧
      Nontrivial (target f y (closedCoefficients u d {y} M) (q+1)) := by
  rw [universal_iff u q c d a b hs hf hM r hr k,onto u q c d a b hs hf hM r] at t
  push Not at t
  obtain ⟨y,hy,ty⟩ := t
  exact ⟨y,hy,DegreeGap.failure u c d a b hf hM hr y (k y hy) q ty⟩

theorem missing (w : ∀ y ∈ E, DegreeGap.Vanishes u d y q M ∨ DegreeGap.Vanishes u d y (q+1) M) :
    Universal u q d M E := by
  apply (universal_iff u q c d a b hs hf hM r hr k).mpr
  apply (onto u q c d a b hs hf hM r).mpr
  exact fun y hy => (w y hy).elim (DegreeGap.good u d y q)
    (DegreeGap.previous u c d a b hf hM hr y (k y hy) q)
end Oka.Grauert.FibreInterpolation
