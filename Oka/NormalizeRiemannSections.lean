module

public import Oka.NormalizeRiemann

/-! Extend across a nowhere dense analytic set to an actual, unique section on an open normal locus. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {E : Set X} {C : ℝ}

/-- Simultaneous extension on an open set of normal points. -/
theorem extend_on (a : Atlas A) (hE : AnalyticSubset A E) (d : Dense Eᶜ)
    (n : ∀ x ∈ U, NormalAt A x) (h : ∀ x ∈ U, Off A E x f) :
    ∃ g, (∀ x ∈ U, Hol A x g) ∧ ∀ x ∈ U, x ∉ E → g x = f x := by
  choose! g hg eq using fun x hx => (n x hx).extend a hE d (h x hx)
  refine ⟨fun x => g x x,?_,fun x hx e =>
    (eventually_nhdsWithin_iff.mp (eq x hx)).self_of_nhds e⟩
  intro x hx
  apply (hg x hx).congr
  filter_upwards [U.isOpen.eventually_mem hx,(hg x hx).near,
    (eventually_nhdsWithin_iff.mp (eq x hx)).eventually_nhds] with y hy t e
  exact eq_of_dense (g := g y) d t.continuousAt (hg y hy).continuousAt
    ((show g x =ᶠ[𝓝[Eᶜ] y] f from eventually_nhdsWithin_iff.mpr e).trans (eq y hy).symm)

theorem section_unique (d : Dense Eᶜ) {s t : Coeff A.R U}
    (e : ∀ x : U, x.val ∉ E → A.ev x s = A.ev x t) : s = t := by
  apply A.ext
  intro x
  rw [← sectionFn_apply s x.property,← sectionFn_apply t x.property]
  apply eq_of_dense d (sectionFn_hol s x.property).continuousAt (sectionFn_hol t x.property).continuousAt
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [U.isOpen.eventually_mem x.property] with y hy r
  rw [sectionFn_apply _ hy,sectionFn_apply _ hy]
  exact e _ r

theorem riemann (a : Atlas A) (hE : AnalyticSubset A E) (d : Dense Eᶜ)
    (n : ∀ x ∈ U, NormalAt A x) (h : ∀ x ∈ U, Off A E x f) :
    ∃! s : Coeff A.R U, ∀ x : U, x.val ∉ E → A.ev x s = f x := by
  obtain ⟨g,hg,e⟩ := extend_on a hE d n h
  obtain ⟨s,t⟩ := Normalize.glue hg
  have k : ∀ x : U, x.val ∉ E → A.ev x s = f x :=
    fun x r => (t x).trans (e x x.property r)
  exact ⟨s,k,fun _ u => section_unique d fun x r => (u x r).trans (k x r).symm⟩
end Oka.Grauert.Normalize
