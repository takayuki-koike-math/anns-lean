module

public import Oka.HyperCompactCoherent
public import Oka.HyperExactMorse

/-! Morse inequalities and additivity for a short exact sequence of coherent modules with compact support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 165000
open scoped Topology
universe w w'
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {d : ℂ →+* Coeff R ⊤} {M N : SheafOfModules.{0} R}
attribute [local instance] DerivedSections.additive
variable (a : IsComplexSpace R d)
open scoped ENat
variable {S : ShortComplex (SheafOfModules.{0} R)}
variable (e : S.ShortExact) (l : CompactCoherent S.X₁) (r : CompactCoherent S.X₃)

theorem cohomDim_iso (d : ℂ →+* Coeff R ⊤) (u : M ≅ N) :
    cohomDim d M = cohomDim d N :=
  funext fun i => Numeric.size_iso _ ((derived R ⊤ i).mapIso u)

theorem sheafChi_iso (d : ℂ →+* Coeff R ⊤) (u : M ≅ N) : sheafChi d M = sheafChi d N :=
  congrArg Curve.alternating (cohomDim_iso d u)

variable (p : (moduleSupport S.X₁).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z)))
variable (q : (moduleSupport S.X₃).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z)))

include a e l r p q

theorem sheaf_morse :
    Numeric.NaturalMorse (fun i => cohomDim d S.X₁ i + cohomDim d S.X₃ i)
      (cohomDim d S.X₂) :=
  let _ := restrict_exact d
  Numeric.exact_morse (ev R ⊤) (ModuleCat.restrictScalars d) e
    (finite_ordinary a l.2 p l.1) (finite_ordinary a r.2 q r.1)

theorem sheaf_add : sheafChi d S.X₂ = sheafChi d S.X₁ + sheafChi d S.X₃ := by
  obtain ⟨k,v⟩ := a.compact_support_dim (l.2.union r.2)
  exact Numeric.NaturalMorse.additive (sheaf_morse a e l r p q) (k := k)
    (fun _ h => cohomDim_vanish a l.2 p l.1 (v subset_union_left l.1) h)
    (fun _ h => cohomDim_vanish a r.2 q r.1 (v subset_union_right r.1) h)

omit p q in
theorem sheafChi_add [T2Space X] : sheafChi d S.X₂ = sheafChi d S.X₁ + sheafChi d S.X₃ :=
  sheaf_add a e l r (fun _ _ _ _ h => disjoint_nhds_nhds.mpr h)
    (fun _ _ _ _ h => disjoint_nhds_nhds.mpr h)
end Oka.Grauert.Hyper
