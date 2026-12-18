module

public import Oka.ForsterRelative
public import Oka.ForsterLocus

/-! The inclusion of an ideal times a coherent sheaf induces a surjection off its zero set and the zero map on the zero set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension AnalyticSets
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]
variable {U : Set X}

variable (P : ClosedIdeal X)

abbrev sub (M : SheafOfModules.{0} X.R) := IdealFamily.subobject X.scalars P.ideal M
abbrev embed (M : SheafOfModules.{0} X.R) := IdealFamily.incl X.scalars P.ideal M
abbrev modIdeal (M : SheafOfModules.{0} X.R) := IdealFamily.quotient X.scalars P.ideal M
abbrev reduce (M : SheafOfModules.{0} X.R) := IdealFamily.proj X.scalars P.ideal M

theorem sub_coherent (m : Coherent X.R M) : Coherent X.R (sub P M) :=
  P.finite.coherent_subobject X.T X.scalars m

theorem mod_coherent (m : Coherent X.R M) : Coherent X.R (modIdeal P M) :=
  P.finite.coherent X.T X.scalars m

theorem off_open : IsOpen P.locusᶜ :=
  (P.finite.analytic X.T X.atlas).closed.isOpen_compl

theorem off_onto (m : Coherent X.R M) : OntoOn (embed P M) P.locusᶜ := by
  intro x hx y
  obtain ⟨v,rfl⟩ := (multiples X.T X.scalars M x).mkQ_surjective y
  have e : P.ideal x = ⊤ := not_not.mp hx
  have h : v ∈ Uniformity.stalkImage X.scalars
      (JetInterpolation.condition X.scalars (IdealFamily.part X.scalars P.ideal M)) x := by
    rw [(P.finite.product X.T X.scalars m.1).image X.scalars x]
    let _ := StalkModule.structureAt X.scalars M x
    dsimp only [IdealFamily.part]
    rw [e,Submodule.top_smul]
    exact Submodule.mem_top
  obtain ⟨z,rfl⟩ := h
  exact ⟨residue (sub P M) x z,rfl⟩

theorem on_zero (M : SheafOfModules.{0} X.R) (x : X) (h : x ∈ P.locus) :
    fibreMap (embed P M) x = 0 := by
  let _ := StalkRing.ring X.T x
  let _ := StalkModule.structureAt X.scalars M x
  apply LinearMap.ext
  intro v
  obtain ⟨t,rfl⟩ := (multiples X.T X.scalars (sub P M) x).mkQ_surjective v
  apply (project_zero X.T X.scalars M x _).mpr
  have e := (IdealFamily.zeros_iff X.T X.atlas P.ideal x).mp h
  exact Submodule.smul_mono e le_rfl
    (JetInterpolation.into_condition X.scalars (IdealFamily.part X.scalars P.ideal M) t)
end Oka.Grauert.Forster
