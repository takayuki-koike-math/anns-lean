module

public import Oka.ClosedFibreVanishing

/-! Closed-fibre Grauert criterion, with simultaneous base change for every locally finitely generated ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase _root_.Oka.Grauert.Perfect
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

include a b hf hM hc flat hr

theorem of_free (q : ℕ) (p : Y) {r : ℕ}
    (l : LocalRank.FreeNear (Parameter.image u M q) p r)
    (t : TraceChange.Good u q p d M) :
    ∀ᶠ y in 𝓝 p, h u M c d q y = r := by
  rw [dimensions u c d a b hf]
  exact FlatFamily.constant_of_free u c d a b hf hM hc flat hr q p l
    ((TraceBase.good u q c p d a b hf).mpr t)

include hD

theorem constant_iff (q : ℕ) (p : Y) (r : ℕ) :
    (∀ᶠ y in 𝓝 p, h u M c d q y = r) ↔
      LocalRank.FreeNear (Parameter.image u M q) p r ∧
        Function.Bijective (TraceBase.beta u q p d b M) := by
  rw [dimensions u c d a b hf,FlatFamily.constant_iff u c d a b hf hM hc flat hr hD]
  exact and_congr_right fun _ => TraceBase.bijective u q c p d a b hf

theorem universal_iff (q : ℕ) (p : Y) (r : ℕ) :
    (∀ᶠ y in 𝓝 p, h u M c d q y = r) ↔
      LocalRank.FreeNear (Parameter.image u M q) p r ∧
        ∀ (P : Ideals S) (l : Local P), Function.Bijective (TraceIdeal.reduce u q p d M l) := by
  have k : FlatAlong u M p d := fun x _ => flat x
  rw [dimensions u c d a b hf,FlatFamily.constant_iff u c d a b hf hM hc flat hr hD,
    FlatFamily.bijective_iff u c d a b hf hM hr p k,TraceBase.good u q c p d a b hf,
    TraceIdeal.test u q c p d a b hf hM hr k]

theorem adjacent (q : ℕ) (p : Y) :
    (∀ᶠ y in 𝓝 p, h u M c d q y = h u M c d q p) ↔
      TraceChange.Good u q p d M ∧ ∀ i, q = i+1 → TraceChange.Good u i p d M := by
  constructor
  · intro e
    obtain ⟨l,t⟩ := (universal_iff u c d a b hf hM hc flat hr hD q p _).mp e
    have k : FlatAlong u M p d := fun x _ => flat x
    have v := (TraceIdeal.test u q c p d a b hf hM hr k).mpr t
    exact ⟨v,(TraceChange.free_iff u q c p d a b hf hM hr k v).mp ⟨_,l⟩⟩
  rintro ⟨v,w⟩
  obtain ⟨r,l⟩ := (TraceChange.free_iff u q c p d a b hf hM hr (fun x _ => flat x) v).mpr w
  have t := of_free u c d a b hf hM hc flat hr q p l v
  exact t.mono fun _ e => e.trans t.self_of_nhds.symm
end Oka.Grauert.ClosedFibre
