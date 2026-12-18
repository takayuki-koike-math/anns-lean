module

public import Oka.LocalBaseOpenness

/-! Descending induction in cohomological degree, bounded locally by the vanishing of the higher direct images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (P : Family D)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (d : ℂ →+* Coeff R ⊤) (k : ∀ x, FlatOver u M d x)
variable (hc : (D.map ⊤).comp c = b.scalars)

include a b hf hM

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem descent (t : ∀ i, q < i → p ∉ exceptional u M i →
    ∃ n, LocalRank.FreeNear (Parameter.image u M i) p n) :
    p ∉ exceptional u M q := by
  obtain ⟨V,m,hv,e⟩ := ImageRank.finite_window u M p a b hf hM
  have w (n : ℕ) : ∀ i, q < i → m ≤ n+i →
      ∃ r, LocalRank.FreeNear (Parameter.image u M i) p r := by
    induction n with
    | zero =>
      intro i hi h
      exact ⟨0,e p hv i (by omega)⟩
    | succ n ih =>
      intro i hi h
      apply t i hi
      exact (outside u M i p).mpr fun j hj => ih j (by omega) (by omega)
  exact (outside u M q p).mpr fun i hi => w m i hi (by omega)

include k hc

theorem vanish (h : number u M q c P p = 0) :
    p ∉ moduleSupport (Parameter.image u M q) := by
  have hfib := finite_level u M q c p (P.equations p) a b hf hM (P.only p) hc 1
  have ht : Subsingleton (cohomology u M q c p (P.equations p) 1) :=
    Module.finrank_zero_iff.mp h
  have e : Function.Surjective (beta u M q c P a p) := fun y => ⟨0,ht.elim _ _⟩
  have r := dimension u M q c p (P.equations p) a b hf hM d (P.only p) (P.regular p)
    (fun x _ => k x) e
  exact (LocalRank.size_zero D c _ p b hc (grauert_on_support u a b hf hM q).1).mp
    (r.symm.trans h)

theorem zero_above (h : ∀ i, q < i → number u M i c P p = 0) :
    p ∉ exceptional u M q :=
  (outside u M q p).mpr fun i hi =>
    ⟨0,LocalRank.free_zero _ _ (vanish u M i c p P a b hf hM d k hc (h i hi))⟩

theorem near_constant (h : p ∉ exceptional u M q)
    {i : ℕ} (hi : q < i) :
    ∀ᶠ y in 𝓝 p, number u M i c P y = number u M i c P p := by
  obtain ⟨n,hn⟩ := (outside u M q p).mp h i hi
  have he := near_size u M q c p P a b hf hM d k h
  filter_upwards [he,LocalRank.FreeNear.eventually _ _ hn] with y hy h'
  rw [hy i hi.le,he.self_of_nhds i hi.le,
    LocalRank.size_of_near D c _ y b hc h',LocalRank.size_of_near D c _ p b hc hn]
end Oka.Grauert.LocalBase
