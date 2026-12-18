module

public import Oka.LocalBaseDescent

/-! On a reduced base, constancy of all higher cohomology numbers characterizes simultaneous base change from the boundary degree onwards. -/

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

include a b hf hM k hc

theorem uniform_constant (h : p ∉ exceptional u M q) :
    ∀ᶠ y in 𝓝 p, ∀ i > q, number u M i c P y = number u M i c P p := by
  obtain ⟨V,m,hv,e⟩ := ImageRank.finite_window u M p a b hf hM
  have t (i : Fin m) : ∀ᶠ y in 𝓝 p, q < i.val →
      number u M i.val c P y = number u M i.val c P p := by
    by_cases hi : q < i.val
    · exact (near_constant u M q c p P a b hf hM d k hc h hi).mono fun _ he _ => he
    · exact Eventually.of_forall fun _ h' => (hi h').elim
  have g := near_size u M q c p P a b hf hM d k h
  filter_upwards [V.isOpen.mem_nhds hv,eventually_all.mpr t,g] with y hy ht hg
  intro i hi
  rcases lt_or_ge i m with lt|ge
  · exact ht ⟨i,lt⟩ hi
  · rw [hg i hi.le,g.self_of_nhds i hi.le,
      LocalRank.size_of_near D c _ y b hc (e y hy i ge),
      LocalRank.size_of_near D c _ p b hc (e p hv i ge)]

theorem near_zero (h : ∀ i, q < i → number u M i c P p = 0) :
    ∀ᶠ y in 𝓝 p, ∀ i > q, number u M i c P y = 0 :=
  (uniform_constant u M q c p P a b hf hM d k hc
    (zero_above u M q c p P a b hf hM d k hc h)).mono
    fun _ hy i hi => (hy i hi).trans (h i hi)

variable (hD : ∀ V, Function.Injective (D.map V))
include hD

theorem constant_iff (h : p ∉ exceptional u M q) (n : ℕ) :
    (∀ᶠ y in 𝓝 p, number u M q c P y = n) ↔
      LocalRank.FreeNear (Parameter.image u M q) p n := by
  rw [← LocalRank.constant_iff D c _ p b hc hD (grauert_on_support u a b hf hM q).1 n]
  apply Filter.eventually_congr
  filter_upwards [near_size u M q c p P a b hf hM d k h] with y hy
  rw [hy q le_rfl]

theorem constant_above :
    p ∉ exceptional u M q ↔ ∀ i > q,
      ∀ᶠ y in 𝓝 p, number u M i c P y = number u M i c P p := by
  refine ⟨fun h _ => near_constant u M q c p P a b hf hM d k hc h,fun e => ?_⟩
  apply descent u M q p a b hf hM
  intro i hi t
  exact ⟨_,(constant_iff u M i c p P a b hf hM d k hc hD t _).mp (e i hi)⟩

theorem tail_constancy :
    (∀ i ≥ q, Function.Bijective (beta u M i c P a p)) ↔
      ∀ᶠ y in 𝓝 p, ∀ i > q, number u M i c P y = number u M i c P p := by
  rw [← tail_iff u M q c p P a b hf hM d k]
  exact ⟨uniform_constant u M q c p P a b hf hM d k hc,fun h =>
    (constant_above u M q c p P a b hf hM d k hc hD).mpr
      fun i hi => h.mono fun _ hy => hy i hi⟩
end Oka.Grauert.LocalBase
