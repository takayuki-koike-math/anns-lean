module

public import ANNS.ChapterIII.PshSameFunctions
public import ANNS.ChapterIII.ReductionRegularSet
public import ANNS.ChapterIII.IntrinsicFunctions
public import ANNS.ChapterIII.ComplexModels

/-! # ANNS III.2.87. For a reduced complex space the section functions of its reduction are exactly the original ones. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

theorem same_reduced (h : IsComplexSpace R) (hr : Reduced R) :
    SameFunctions (base h) (ReducedFunctions.functions h hr) := by
  constructor
  · intro V s
    let f := (fixed hr).inv
    let W := (Opens.map f.val.base).obj ((nil R).pre V)
    have he (p : R.space) : topology R (f.val.base p) = p :=
      congrArg (fun q : R ⟶ R ↦ q.val.base p) (fixed hr).inv_hom_id
    have i : V ≤ W := by
      intro p hp
      change topology R (f.val.base p) ∈ V
      rwa [he]
    let b : Sections R.space W := f.val.c.app (op ((nil R).pre V)) s
    refine ⟨R.space.presheaf.map (homOfLE i).op b,fun x ↦ ?_⟩
    let p : W := ⟨x.val,i x.property⟩
    have e : (⟨f.val.base p.val,p.property⟩ : (nil R).pre V) = ThickModel.point (R := R) x :=
      Subtype.ext ((topology R).injective (he x.val))
    exact (AnalyticGeometry.value_res (R := R) i b x).trans
      ((LocRingSpC.remark_3_95 f (V := (nil R).pre V) p s).trans
        (congrArg (fun y : (nil R).pre V ↦ (object R).value (U := (nil R).pre V) y s) e))
  exact fun V s ↦ ⟨(nil R).restriction V s,fun z ↦ ThickModel.value_eq z s h⟩

theorem same_manifold (hm : IsComplexManifold R) :
    SameFunctions (base (example_2_31_i hm)) hm.chart.atlas.oka := by
  refine (same_reduced _ (Components.manifold_reduced hm)).trans ⟨?_,?_⟩
  · exact fun V s ↦ ⟨hm.chart.sections V s,fun z ↦ hm.chart.sections_value V s z⟩
  intro V t
  let s := (hm.chart.sections V).symm t
  refine ⟨s,fun z ↦ ?_⟩
  rw [← show (hm.chart.sections V) s = t from (hm.chart.sections V).apply_symm_apply t]
  exact (hm.chart.sections_value V s z).symm

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
