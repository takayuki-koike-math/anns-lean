module

public import Oka.RingedAnalyticMap
public import Oka.GrauertLocalRelative

/-! Grauert coherence for a scalar-preserving sheaf map between spaces given locally by analytic charts. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.LocallyAnalytic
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
variable (a : LocallyAnalytic R d) (b : LocallyAnalytic S c) (m : ComplexMap σ d c)
variable {M L : SheafOfModules.{0} R}

include a b m

theorem grauert_on_support (h : ProperSupport f M) (s : SeparatedOnSupport f M)
    (t : Coherent R M) (q : ℕ) :
    Coherent S (((direct σ).rightDerived q).obj M) :=
  Grauert.grauert_separated_on_support (a.lift b m) a.atlas b.atlas h s t q

theorem grauert (h : IsProperMap f) (s : IsSeparatedMap f)
    (t : Coherent R M) (q : ℕ) :
    Coherent S (((direct σ).rightDerived q).obj M) :=
  Grauert.grauert_separated (a.lift b m) a.atlas b.atlas h s t q

theorem grauert_hausdorff [T2Space X] [T2Space Y] (h : IsProperMap f)
    (t : Coherent R M) (q : ℕ) :
    Coherent S (((direct σ).rightDerived q).obj M) :=
  Grauert.grauert_hausdorff (a.lift b m) a.atlas b.atlas h t q

theorem direct_structure (h : IsProperMap f) (s : IsSeparatedMap f) :
    Coherent S (push σ (SheafOfModules.unit R)) :=
  coherent_via_iso (zeroth σ _).symm (a.grauert b m h s a.coherent 0)

theorem structure_image (h : IsProperMap f) (s : IsSeparatedMap f) (q : ℕ) :
    Coherent S (((direct σ).rightDerived q).obj (SheafOfModules.unit R)) :=
  a.grauert b m h s a.coherent q
end Oka.Grauert.Ringed.LocallyAnalytic
