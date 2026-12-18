module

public import Oka.HigherSupport
public import Oka.SerreSupport

/-! A nonproper map with a nonzero coherent coefficient sheaf proper over the base. The line, its origin and the map require no analytic input from the caller. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LineSupport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Serre



abbrev Line := ↥(univ : Set ℂ)
abbrev A := subspace (univ : Set ℂ)
abbrev origin : Line := ⟨0,trivial⟩
abbrev F := Remmert.QuotientSheaf A {origin}

local instance : LocallyCompactSpace Line := isClosed_univ.locallyCompactSpace

theorem presentation : Presentation A (Subtype.val : Line → ℂ) :=
  subspace_presentation (fun p _ => Second.AnalyticSetAt.full p)

theorem atlas : Atlas A := (embeddings presentation).atlas

theorem analytic : AnalyticSubset A {origin} := by
  apply (analytic_iff_ambient presentation).mpr
  intro p
  rw [image_singleton]
  refine ⟨1,fun _ => id,fun _ => analyticAt_id,?_⟩
  filter_upwards with z
  simp

theorem coherent : Coherent A.R F := Remmert.quotient_coherent atlas analytic

theorem support : moduleSupport F = {origin} :=
  (Remmert.quotient_support A {origin}).trans isClosed_singleton.closure_eq

theorem compact : IsCompact (moduleSupport F) := support.symm ▸ isCompact_singleton

abbrev projection := toPoint (terminal Line) atlas point

theorem proper_support : ProperSupport (terminal Line) F :=
  properSupport_of_compact _ compact

theorem not_proper : ¬ IsProperMap (terminal Line) := by
  intro h
  have hc : IsCompact (univ : Set Line) := h.isCompact_preimage isCompact_univ
  have hv := hc.image (continuous_subtypeVal (p := fun x : ℂ => x ∈ (univ : Set ℂ)))
  rw [image_univ,Subtype.range_val] at hv
  exact noncompact_univ ℂ hv

theorem direct_coherent (q : ℕ) :
    Coherent point.R (((direct projection.ringMap).rightDerived q).obj F) :=
  proper_on_support projection atlas point_atlas proper_support coherent q

theorem finite (q : ℕ) :
    let _ := complexModule atlas.scalars F q
    FiniteDimensional ℂ ((under F).H q) :=
  cartan_serre_support atlas compact coherent q

theorem hzero_nontrivial : Nontrivial ((under F).H 0) := by
  let s := action (Remmert.quotientMap A {origin}) ⊤ (1 : Coeff A.R ⊤)
  refine ⟨hzero F s,0,fun h => ?_⟩
  have e := (Remmert.quotient_zero_iff (A := A) {origin}
    (1 : Coeff A.R ⊤)).mp ((hzero F).map_eq_zero_iff.mp h)
  exact one_ne_zero ((map_one (A.ev ⟨origin,trivial⟩)).symm.trans
    (e ⟨origin,trivial⟩ rfl))

end Oka.Grauert.LineSupport
