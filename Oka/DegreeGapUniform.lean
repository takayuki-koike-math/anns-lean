module

public import Oka.DegreeGapIsolated
public import Oka.JointTrivialization

/-! On one common neighbourhood all higher direct images trivialize, fibre ranks are constant and every ideal comparison is invertible. -/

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

def Uniform (M : SheafOfModules.{0} R) : Prop :=
  ∃ (W : Opens Y) (_ : p ∈ W) (m : ℕ),
    (∀ i ≥ m, ClosedFibre.h u M c d i p = 0) ∧
    (∀ i, ImageRank.TrivialOn (Parameter.image u M i) W (ClosedFibre.h u M c d i p)) ∧
    ∀ y ∈ W, ∀ i, ClosedFibre.h u M c d i y = ClosedFibre.h u M c d i p ∧
      ∀ (P : Ideals S) (l : Local P), Function.Bijective (TraceIdeal.reduce u i y d M l)

include a b hf hM hc flat hr

theorem uniform_iff : Uniform u c d p M ↔ p ∉ ImageRank.singular u M := by
  constructor
  · rintro ⟨W,hp,_,_,t,_⟩
    exact (ImageRank.outside u M p).mpr fun i => ⟨_,W,hp,t i⟩
  intro v
  obtain ⟨W,hp,m,r,e,t⟩ := ImageRank.trivialize u M p a b hf hM v
  have w (y) (hy : y ∈ W) (i : ℕ) :
      ClosedFibre.h u M c d i y = r i ∧
      ∀ (P : Ideals S) (l : Local P), Function.Bijective (TraceIdeal.reduce u i y d M l) := by
    have L (j) : LocalRank.FreeNear (Parameter.image u M j) y (r j) := ⟨W,hy,t j⟩
    have fl : FlatAlong u M y d := fun x _ => flat x
    have h := (FlatFamily.all_degrees u c d a b hf hM hr y fl).mp (fun j => ⟨_,L j⟩) i
    rw [ClosedFibre.dimensions u c d a b hf]
    exact ⟨(FlatFamily.size_eq u c d a b hf hM hr y fl i h).trans
      (LocalRank.size_of_near D c _ y b hc (L i)),
      (TraceIdeal.test u i c y d a b hf hM hr fl).mp ((TraceBase.good u i c y d a b hf).mp h)⟩
  refine ⟨W,hp,m,fun i hi => (w p hp i).1.trans (e i hi),fun i => ?_,fun y hy i => ?_⟩
  · rw [(w p hp i).1]
    exact t i
  · exact ⟨(w y hy i).1.trans (w p hp i).1.symm,(w y hy i).2⟩

theorem uniform (w : Separated u d p M) : Uniform u c d p M :=
  (uniform_iff u c d a b hf hM hc flat hr p).mpr
    (simultaneous u c d a b hf hM hr p (fun x _ => flat x) w)
end Oka.Grauert.DegreeGap
