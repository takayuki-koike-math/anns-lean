module

public import Oka.RingedAnalyticOpen
public import Oka.AnalyticSpaceValues
public import Oka.AnalyticSpaceOpenIso

/-! Composition of open charts and compatibility with the existing category of analytic spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable {K : AnalyticSpace} {j : TopCat.of K ⟶ TopCat.of Y} {τ : Arrow K.R S j}
variable {U V : Opens X} {P Q : Opens Y}

variable {Z : Type} [TopologicalSpace Z]
variable {L : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {r : ℂ →+* Coeff L ⊤}
variable {k : TopCat.of Y ⟶ TopCat.of Z} {η : Arrow S L k}

def compose (σ : Arrow R S f) (η : Arrow S L k) : Arrow R L (f ≫ k) :=
  η ≫ ((Opens.map k).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Z) (Opens.grothendieckTopology Y)).map σ

theorem compose_pull (W : Opens Z) (s : Coeff L W) :
    pull (compose σ η) W s = pull σ (pre k W) (pull η W s) := rfl

theorem ComplexMap.comp (u : ComplexMap σ d c) (v : ComplexMap η c r) :
    ComplexMap (compose σ η) d r := by
  intro z
  change pull σ ⊤ (pull η ⊤ (r z)) = d z
  rw [v z,u z]

theorem OpenChart.comp (i : OpenChart σ) (l : OpenChart η) :
    OpenChart (compose σ η) where
  embedding := l.embedding.comp i.embedding
  sections W h := by
    have m : (W : Set Z) ⊆ Set.range k := by
      intro z hz
      obtain ⟨x,rfl⟩ := h hz
      exact ⟨f x,rfl⟩
    have n : (pre k W : Set Y) ⊆ Set.range f := by
      intro y hy
      obtain ⟨x,e⟩ := h hy
      exact ⟨x,l.embedding.injective e⟩
    exact (i.sections (pre k W) n).comp (l.sections W m)

theorem OpenChart.of_immersion {H : AnalyticSpace} {i : H ⟶ K}
    (e : AnalyticSpace.OpenImmersion i) : OpenChart i.lift.σ :=
  of_stalk e.embedding e.stalk

theorem LocallyAnalytic.model (K : AnalyticSpace) : LocallyAnalytic K.R K.scalars := by
  intro y
  let i := 𝟙 K
  exact ⟨K,i.base,i.lift.σ,OpenChart.of_immersion (AnalyticSpace.OpenImmersion.identity K),
    i.constants,y,rfl⟩
end Oka.Grauert.Ringed
