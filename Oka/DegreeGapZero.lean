module

public import Oka.DegreeGapNakayama

/-! A missing degree forces base change in that degree and in its predecessor, including over a nonreduced base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DegreeGap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars) (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S)) (hD : ∀ V, Function.Injective (D.map V))
variable (p : Y) (k : FlatAlong u M p d) (q : ℕ)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem good (t : Vanishes u d p q M) : TraceChange.Good u q p d M :=
  fun _ => ⟨0,t.elim _ _⟩

include c a b hf hM hr k

theorem vanishes_iff :
    Vanishes u d p q M ↔ Subsingleton (target f p M q) ∧ TraceChange.Good u q p d M := by
  constructor
  · intro z
    have v := good u d p q z
    exact ⟨(reduction_zero u c a b hf hM p q le_rfl
      ((TraceChange.reduction_iff u q c p d a b hf hM hr k).mpr v)).mp z,v⟩
  · rintro ⟨e,v⟩
    exact (reduction_zero u c a b hf hM p q le_rfl
      ((TraceChange.reduction_iff u q c p d a b hf hM hr k).mpr v)).mpr e

theorem free_zero (t : Vanishes u d p q M) :
    LocalRank.FreeNear (Parameter.image u M q) p 0 := by
  have z := ((vanishes_iff u c d a b hf hM hr p k q).mp t).1
  exact LocalRank.free_zero _ _ ((TraceFamily.zero_iff u q c p a b hf hM).mp z)

theorem previous (t : Vanishes u d p (q+1) M) : TraceChange.Good u q p d M :=
  (TraceChange.free_iff u (q+1) c p d a b hf hM hr k (good u d p (q+1) t)).mp
    ⟨0,free_zero u c d a b hf hM hr p k (q+1) t⟩ q rfl
end Oka.Grauert.DegreeGap
