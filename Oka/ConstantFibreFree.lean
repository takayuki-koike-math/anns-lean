module

public import Oka.ConstantFibreDimension

/-! Grauert's theorem on locally constant fibre dimensions, including the converse and the exact rank. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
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
variable (P : LocalBase.Family D) (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))
variable (hD : ∀ V, Function.Injective (D.map V))
include a b hf hM hc flat hr hD

theorem constant_comparison (q : ℕ) (p : Y)
    (e : ∀ᶠ y in 𝓝 p, LocalBase.number u M q c P y = LocalBase.number u M q c P p) :
    LocalRank.FreeNear (Parameter.image u M q) p (LocalBase.number u M q c P p) ∧
      Function.Bijective (LocalBase.beta u M q c P a p) := by
  obtain ⟨t,r⟩ := (dimension_iff u c d a b hf hM hc P flat hr hD q p).mp e
  exact ⟨LocalBase.rank u M q c p (P.equations p) a b hf hM d (P.only p) (P.regular p) (fun x _ => flat x) hc t r,(bijective_iff u c d a b hf hM P flat q p).mpr t⟩

theorem constant_iff_free (q : ℕ) (p : Y) (r : ℕ) :
    (∀ᶠ y in 𝓝 p, LocalBase.number u M q c P y = r) ↔
      LocalRank.FreeNear (Parameter.image u M q) p r ∧
        Function.Bijective (LocalBase.beta u M q c P a p) := by
  constructor
  · intro h
    have t := h.self_of_nhds
    subst r
    exact constant_comparison u c d a b hf hM hc P flat hr hD q p h
  · rintro ⟨l,t⟩
    have e : LocalBase.number u M q c P p = r :=
      (LocalBase.dimension u M q c p (P.equations p) a b hf hM d (P.only p) (P.regular p) (fun x _ => flat x) t.2).trans
        (LocalRank.size_of_near D c _ p b hc l)
    rw [← e,dimension_iff u c d a b hf hM hc P flat hr hD]
    refine ⟨t.2,?_⟩
    rintro i rfl
    exact (LocalBase.locally_free_iff u M i c p (P.equations p) a b hf hM d (P.only p) (P.regular p) (fun x _ => flat x) t.2).mp ⟨_,l⟩
end Oka.Grauert.Perfect
