module

public import Oka.LocalDimensionVanishing
public import Oka.LocalDimensionModuleStrata

/-! Uniform vanishing above a local fibre bound for every coherent sheaf with smaller support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {q d n k : ℕ}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {T : Thickening R A} {H : Thickening S B} {g : Map A B f}

variable (u : Layers.Lift T H g) (a : Atlas A) (b : Atlas B)

include a b

theorem uniform (e : AnalyticSubset A E) (p : IsProperMap (fun x : E => f x.val))
    (s : ∀ y : Y, (E ∩ Fiber f y).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z)))
    (l : Bounded A (E ∩ Fiber f y) d) :
    ∃ P : Opens Y, y ∈ P ∧ ∀ {L : SheafOfModules.{0} R}, moduleSupport L ⊆ E →
      Coherent R L → ∀ q > d, ZeroOn (((direct u.σ).rightDerived q).obj L) P := by
  let P : Opens Y := ⟨_,open_bound a b g e p s d⟩
  refine ⟨P,l,?_⟩
  intro L i m q k
  have h : ProperSupport f L :=
    p.comp (Topology.IsClosedEmbedding.inclusion i ((support_closed L).preimage
      continuous_subtypeVal)).isProperMap
  have t : SeparatedOnSupport f L := by
    intro z x hx w hw v
    exact s z ⟨i hx.1,hx.2⟩ ⟨i hw.1,hw.2⟩ v
  apply zeroOn_iff.mpr
  intro z hz
  have v : Bounded A (E ∩ Fiber f z) d := hz
  exact off_support u a b h t m (v.subset (fun _ hx => ⟨i hx.1,hx.2⟩)) k

theorem uniform_module (c : ℂ →+* Coeff R ⊤) (h : ProperSupport f M)
    (s : SeparatedOnSupport f M) (m : Coherent R M)
    (l : ∀ x, f x = y → fibreDim u c M x ≤ d) :
    ∃ P : Opens Y, y ∈ P ∧ ∀ {L : SheafOfModules.{0} R}, moduleSupport L ⊆ moduleSupport M →
      Coherent R L → ∀ q > d, ZeroOn (((direct u.σ).rightDerived q).obj L) P :=
  uniform u a b (support_analytic_thickening T a m) h s ((fibre_bound_iff c u a b m y d).mpr l)
end Oka.Grauert.LocalDimension
