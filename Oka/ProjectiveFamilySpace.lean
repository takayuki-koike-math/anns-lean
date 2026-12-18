module

public import Oka.SphereFunctions
public import Oka.CurveDomains
public import Oka.GrauertProjection

/-! The product of the projective line with the complex plane. The projection is proper and all fibres are infinite. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace


scoped instance productCharts : ChartedSpace (ℂ × ℂ) (P × ℂ) :=
  prodChartedSpace ℂ P ℂ ℂ

abbrev totalOpen : Opens (P × ℂ) := ⊤
abbrev Total := ↥totalOpen
abbrev A := manifold (ℂ × ℂ) totalOpen
abbrev B := LineSupport.A
abbrev Base := LineSupport.Line
abbrev structureModule := SheafOfModules.unit A.R

scoped instance totalManifold : IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (P × ℂ) := by
  rw [modelWithCornersSelf_prod]
  exact inferInstanceAs (IsManifold (𝓘(ℂ).prod 𝓘(ℂ)) ∞ (P × ℂ))

theorem totalAtlas : Atlas A := finite_model_atlas (ℂ × ℂ) totalOpen

def pair (x : Sphere) (p : Base) : Total := ⟨(x.val,p.val),trivial⟩

def fst : TopCat.of Total ⟶ TopCat.of Sphere :=
  TopCat.ofHom ⟨fun x => ⟨x.val.1,trivial⟩,
    (continuous_fst.comp continuous_subtypeVal).subtype_mk _⟩

def π : TopCat.of Total ⟶ TopCat.of Base :=
  TopCat.ofHom ⟨fun x => ⟨x.val.2,trivial⟩,
    (continuous_snd.comp continuous_subtypeVal).subtype_mk _⟩

def slice (p : Base) : TopCat.of Sphere ⟶ TopCat.of Total :=
  TopCat.ofHom ⟨fun x => pair x p,
    (continuous_subtypeVal.prodMk continuous_const).subtype_mk _⟩

@[simp] theorem fst_pair (x : Sphere) (p : Base) : fst (pair x p) = x := rfl
@[simp] theorem π_pair (x : Sphere) (p : Base) : π (pair x p) = p := rfl
@[simp] theorem pair_fst (x : Total) : pair (fst x) (π x) = x := rfl

theorem fibre (p : Base) : Fiber π p = range (slice p) := by
  ext x
  constructor
  · intro h
    exact ⟨fst x,by change pair (fst x) p = x; rw [← show π x = p from h,pair_fst]⟩
  · rintro ⟨y,rfl⟩
    rfl

theorem proper : IsProperMap π :=
  (Homeomorph.Set.univ ℂ).symm.isProperMap.comp
    (proper_snd (K := P) (Y := ℂ) |>.comp (Homeomorph.Set.univ (P × ℂ)).isProperMap)

theorem embedding (p : Base) : Topology.IsClosedEmbedding (slice p) := by
  apply (slice p).hom.continuous.isClosedEmbedding
  exact Function.LeftInverse.injective (f := slice p) (g := fst) (fun _ => rfl)

theorem infinite (p : Base) : (Fiber π p).Infinite := by
  rw [fibre]
  have hi : Function.Injective (phi false) := (phi_open false).injective
  exact Set.infinite_range_of_injective ((embedding p).injective.comp hi) |>.mono
    (Set.range_comp_subset_range _ _)

end Oka.Grauert.ProjectiveFamily
