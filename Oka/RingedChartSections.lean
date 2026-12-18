module

public import Oka.RingedChartStalk
public import Oka.AnalyticChartPresentation

/-! Descent of local sections of the bundle of germs and extension of dependent data along a chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.OpenChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Ringed.Arrow R S f}
variable {U V W : Opens X} {P Q L : Opens Y} {x : X}
variable {A : Functions X} {B : Functions Y} {T : Thickening R A}
variable {π : S ⟶ B.R} {g : Grauert.Map A B f}
variable {E : Thickening S B} {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {u : Layers.Lift T E g}

theorem sectionAt (e : OpenChart σ) {v : ∀ y, stalk S y}
    (h : SectionAt R x (fun t => scalar σ t (v (f t)))) :
    SectionAt S (f x) v := by
  obtain ⟨U,k,a,w⟩ := h
  obtain ⟨P,t,rfl⟩ := e.image U
  obtain ⟨b,rfl⟩ := (e.sections P t).surjective a
  refine ⟨P,k,b,?_⟩
  intro y hy
  obtain ⟨z,rfl⟩ := t hy
  exact e.scalar_inj z ((scalar_germ σ z hy b).trans (w z hy))

theorem extend_data {G : Y → Type} (i : Function.Injective f)
    (d : ∀ x : X, G (f x)) (b : ∀ y : Y, G y) :
    ∃ a : ∀ y : Y, G y, ∀ x : X, a (f x) = d x := by
  have h (y : Y) : ∃ a : G y, ∀ (x : X) (k : f x = y), a = k ▸ d x := by
    by_cases hy : y ∈ Set.range f
    · obtain ⟨x,rfl⟩ := hy
      refine ⟨d x,fun w k => ?_⟩
      have t := i k
      subst w
      rfl
    exact ⟨b y,fun x k => False.elim (hy ⟨x,k⟩)⟩
  choose a e using h
  exact ⟨a,fun x => e _ x rfl⟩
end Oka.Grauert.Ringed.OpenChart
