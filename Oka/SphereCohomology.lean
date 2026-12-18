module

public import Oka.SphereAtlas
public import Oka.SerreSupport

/-! Cohomological dimension at most one, Cartan–Serre finiteness, and the actual higher direct images for the projection to a point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveLine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Serre Resolution
variable {M : SheafOfModules.{0} O.R}


theorem vanishing (h : Coherent O.R M) (n : ℕ) :
    Subsingleton ((under M).H (n+2)) := by
  let J := injectiveResolution M
  apply vanishing_of_exact J (n+1)
  have hh (b : Bool) := exactOn J (n+1) ((affine_stein b).acyclic h _ (by omega))
  have he := exact_union J (hh false) (hh true)
    (exactOn J n (overlap_stein.acyclic h _ (by omega)))
  rwa [affine_cover] at he

theorem finite (h : Coherent O.R M) (q : ℕ) :
    let _ := complexModule sphere_atlas.scalars M q
    FiniteDimensional ℂ ((under M).H q) :=
  cartan_serre sphere_atlas h q

abbrev projection := toPoint (terminal Sphere) sphere_atlas point

theorem proper : IsProperMap (terminal Sphere) := proper_terminal

abbrev higher (M : SheafOfModules.{0} O.R) (q : ℕ) :=
  ((direct projection.ringMap).rightDerived q).obj M

theorem direct_coherent (h : Coherent O.R M) (q : ℕ) :
    Coherent point.R (higher M q) :=
  proper_coherent projection sphere_atlas point_atlas proper h q

def comparison (M : SheafOfModules.{0} O.R) (q : ℕ) :
    Sec (higher M q) ⊤ ≃+ (under M).H q :=
  let _ : Nonempty Pt := ⟨⟨0,trivial⟩⟩
  let _ := Module.compHom (Sec (higher M q) ⊤) point_atlas.scalars
  let _ := complexModule ((pull projection.ringMap ⊤).comp point_atlas.scalars) M q
  (pointEquiv projection.ringMap point_atlas.scalars M q).toAddEquiv

theorem direct_nontrivial {q : ℕ} (h : Nontrivial ((under M).H q)) :
    Nontrivial (Sec (higher M q) ⊤) :=
  (comparison M q).toEquiv.nontrivial

end Oka.Grauert.ProjectiveLine
