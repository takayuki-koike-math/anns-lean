module

public import Oka.FlatFamilyUniform

/-! Uniform numerical criterion for a whole tail of comparison maps on a reduced base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))
include a b hf hM hc flat hr

theorem uniform_constant (q : ℕ) (p : Y) (e : p ∉ LocalBase.exceptional u M q) :
    ∀ᶠ y in 𝓝 p, ∀ i > q, h u M c b i y = h u M c b i p := by
  obtain ⟨W,hp,v⟩ := trivialize_above u c d a b hf hM hc flat hr q p e
  have ho := (LocalBase.analytic u M q c a b hf hM hc hr).closed.isOpen_compl
  filter_upwards [W.isOpen.mem_nhds hp,ho.mem_nhds e] with y hy t
  intro i hi
  have z := (tail_onto u c d a b hf hM hr y (fun x _ => flat x) q).mp t i hi.le
  exact (size_eq u c d a b hf hM hr y (fun x _ => flat x) i z).trans
    (LocalRank.size_of_near D c _ y b hc ⟨W,hy,v i hi⟩)

variable (hD : ∀ V, Function.Injective (D.map V))
include hD

theorem constant_above (q : ℕ) (p : Y) :
    p ∉ LocalBase.exceptional u M q ↔ ∀ i > q,
      ∀ᶠ y in 𝓝 p, h u M c b i y = h u M c b i p := by
  refine ⟨fun e i hi => (uniform_constant u c d a b hf hM hc flat hr q p e).mono
    fun _ t => t i hi,fun r => ?_⟩
  apply (LocalBase.outside u M q p).mpr
  exact fun i hi => ⟨_,(constant_comparison u c d a b hf hM hc flat hr hD i p (r i hi)).1⟩

theorem tail_constancy (q : ℕ) (p : Y) :
    (∀ i ≥ q, Function.Bijective (beta u M c a b i p)) ↔
      ∀ᶠ y in 𝓝 p, ∀ i > q, h u M c b i y = h u M c b i p := by
  rw [← tail u c d a b hf hM hr p (fun x _ => flat x)]
  exact ⟨uniform_constant u c d a b hf hM hc flat hr q p,fun e =>
    (constant_above u c d a b hf hM hc flat hr hD q p).mpr
      fun i hi => e.mono fun _ w => w i hi⟩
end Oka.Grauert.FlatFamily
