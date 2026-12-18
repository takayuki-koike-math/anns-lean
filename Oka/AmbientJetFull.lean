module

public import Oka.AnalyticChartPresentation
public import Oka.SteinFactorAffine

/-! Represent germs on the whole ambient vector space by actual functions analytic at the specified point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AmbientJet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm AnalyticChart RegularSequence
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

abbrev Full (V : Type) := ↥(univ : Set V)

abbrev whole (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] := subspace (univ : Set V)

abbrev pt (x : V) : Full V := ⟨x,trivial⟩

theorem presentation : Stein.Presentation (whole V) (Subtype.val : Full V → V) :=
  subspace_presentation fun _ _ =>
    ⟨0,Fin.elim0,fun i => Fin.elim0 i,Eventually.of_forall fun _ =>
      ⟨fun _ i => Fin.elim0 i,fun _ => trivial⟩⟩

theorem atlas (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] : Atlas (whole V) :=
  let _ : LocallyCompactSpace (Full V) := isClosed_univ.locallyCompactSpace
  (embeddings presentation).atlas

variable {p : V} {F G : V → ℂ}

theorem analytic_iff {w : Full V → ℂ} :
    Hol (whole V) (pt p) w ↔ AnalyticAt ℂ (w ∘ pt) p := by
  have m := param_of_presentation (presentation (V := V)) (v := pt) (fun _ => rfl) (pt p)
  rw [m.represent]
  constructor
  · rintro ⟨g,h,k⟩
    apply h.congr
    have t : Continuous (pt : V → Full V) := continuous_id.subtype_mk _
    exact ((t.tendsto p).eventually k).mono fun z e => e.symm
  exact fun h => ⟨w ∘ pt,h,Filter.EventuallyEq.rfl⟩

abbrev base (p : V) := baseStalk (whole V) (pt p)

abbrev germAt (p : V) (F : V → ℂ) : base p :=
  value (whole V) (pt p) (F ∘ Subtype.val)

theorem represents_germ (h : AnalyticAt ℂ F p) :
    Rep (whole V) (germAt p F) (F ∘ Subtype.val) :=
  rep_value (analytic_iff.mpr h)

theorem equal (h : AnalyticAt ℂ F p) (k : AnalyticAt ℂ G p) (e : germAt p F = germAt p G) :
    F =ᶠ[𝓝 p] G := by
  have r := represents_germ h
  rw [e] at r
  have t : Continuous (pt : V → Full V) := continuous_id.subtype_mk _
  exact (t.tendsto p).eventually (r.eq (represents_germ k))

theorem has_rep (a : base p) : ∃ F : V → ℂ, AnalyticAt ℂ F p ∧ germAt p F = a := by
  obtain ⟨w,h⟩ := represents (A := whole V) a
  exact ⟨w ∘ pt,analytic_iff.mp h.hol,value_eq h⟩
end Oka.Grauert.AmbientJet
