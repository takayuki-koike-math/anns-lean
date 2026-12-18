module

public import Oka.LocalBaseFamily

/-! Uniform control in all higher degrees on a single neighbourhood, with upper semicontinuity at the boundary degree. -/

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
theorem neighbours (h : p ∉ exceptional u M q) :
    ∀ᶠ y in 𝓝 p, y ∉ exceptional u M q := by
  obtain ⟨V,m,hv,e⟩ := ImageRank.finite_window u M p a b hf hM
  have t (i : Fin m) : ∀ᶠ y in 𝓝 p, q < i.val →
      ∃ n, LocalRank.FreeNear (Parameter.image u M i.val) y n := by
    by_cases hi : q < i.val
    · obtain ⟨n,hn⟩ := (outside u M q p).mp h _ hi
      exact (LocalRank.FreeNear.eventually _ _ hn).mono fun y hy _ => ⟨n,hy⟩
    · exact Eventually.of_forall fun _ h' => (hi h').elim
  filter_upwards [V.isOpen.mem_nhds hv,eventually_all.mpr t] with y hy he
  refine (outside u M q y).mpr fun i hi => ?_
  rcases lt_or_ge i m with lt|ge
  · exact he ⟨i,lt⟩ hi
  · exact ⟨0,e y hy i ge⟩

include k

theorem open_tail :
    IsOpen {y | ∀ i, q ≤ i → Function.Bijective (beta u M i c P a y)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  exact (neighbours u M q y a b hf hM ((tail_iff u M q c y P a b hf hM d k).mpr hy)).mono
    fun x hx => (tail_iff u M q c x P a b hf hM d k).mp hx

theorem near_size (h : p ∉ exceptional u M q) :
    ∀ᶠ y in 𝓝 p, ∀ i ≥ q, number u M i c P y =
      LocalRank.size D c (Parameter.image u M i) y :=
  (neighbours u M q p a b hf hM h).mono fun y hy i hi =>
    numbers u M i c y P a b hf hM d k (fun hh => hy (decreasing u M i hi hh))

include hc in
theorem upper (h : p ∉ exceptional u M q) :
    ∀ᶠ y in 𝓝 p, number u M q c P y ≤ number u M q c P p := by
  filter_upwards [near_size u M q c p P a b hf hM d k h,
    LocalRank.upper D c _ b hc (grauert_on_support u a b hf hM q) p] with y he hy
  rwa [he q le_rfl,numbers u M q c p P a b hf hM d k h]
end Oka.Grauert.LocalBase
