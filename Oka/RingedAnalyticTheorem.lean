module

public import Oka.RingedAnalyticSpace
public import Oka.RingedAnalyticBounds
public import Oka.RingedAnalyticImage

/-! Grauert's theorem in terms of finite local equations and a sheaf map of complex algebras, including the proper-on-support version and the uniform dimension bound. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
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
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable {M L : SheafOfModules.{0} R}

include a b m

/-- Separation and properness only concern the support. -/
theorem grauert_on_support (p : ProperSupport f M) (s : SeparatedOnSupport f M)
    (t : Coherent R M) (q : ℕ) : Coherent S (((direct σ).rightDerived q).obj M) :=
  a.analytic.grauert_on_support b.analytic m p s t q

/-- For a Hausdorff source the separation condition is automatic. -/
theorem grauert_support [T2Space X] (p : ProperSupport f M) (t : Coherent R M) (q : ℕ) :
    Coherent S (((direct σ).rightDerived q).obj M) :=
  a.grauert_on_support b m p (fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) t q

/-- No dimension bound on the fibres, no global countability assumption. -/
theorem grauert [T2Space X] (p : IsProperMap f) (t : Coherent R M) (q : ℕ) :
    Coherent S (((direct σ).rightDerived q).obj M) :=
  a.grauert_support b m (properSupport_of_proper p M) t q

theorem grauert_compact [T2Space X] [T2Space Y]
    (p : ∀ F : Set Y, IsCompact F → IsCompact (moduleSupport M ∩ f ⁻¹' F))
    (t : Coherent R M) (q : ℕ) : Coherent S (((direct σ).rightDerived q).obj M) := by
  let _ := b.analytic.locallyCompact
  exact a.grauert_support b m (properSupport_iff.mpr p) t q

theorem compact_bound [T2Space X] (p : IsProperMap f) {F : Set Y} (h : IsCompact F) :
    ∃ (P : Opens Y) (n : ℕ), F ⊆ P ∧ ∀ {L : SheafOfModules.{0} R},
      Coherent R L → ∀ q ≥ n, ZeroOn (((direct σ).rightDerived q).obj L) P := by
  obtain ⟨P,n,i,k⟩ := a.analytic.compact_bound b.analytic m
    (properSupport_of_proper p (SheafOfModules.unit R))
    (fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) h
  exact ⟨P,n,i,fun {L} l => k (ProperBase.support_unit L) l⟩
end Oka.Grauert.Ringed.IsComplexSpace
