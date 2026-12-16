module

public import ANNS.ChapterII.RankDescentLine
public import ANNS.ChapterII.BundleSheafHom
public import ANNS.ChapterI.GaugeNative
public import ANNS.ChapterI.FlatCocycleVectorBundle

/-! # ANNS II.3.103. Pointwise evaluation of matrices over a sheaf of regular complex functions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

abbrev atPoint (B : Functions S) (x : U) : R (space B) U →+* ℂ := value B x

def evaluate (B : Functions S) (x : U) :
    GLr (X := space B) r U →* CousinData.Vector.GLr r :=
  GeneralLinearGroup.map (atPoint B x)

theorem evaluate_entry (x : U) (g : GLr (X := space B) r U) (i j : Fin r) :
    (evaluate B x g).val i j = atPoint B x (g.val i j) := rfl

theorem evaluate_res (l : T ≤ U) (x : T) (g : GLr (X := space B) r U) :
    evaluate B x (resGL l g) = evaluate B ⟨x.val,l x.property⟩ g := by
  apply Units.ext
  ext i j
  rfl

def evaluateOn (B : Functions S) (g : GLr (X := space B) r U) (x : S) :
    CousinData.Vector.GLr r := if h : x ∈ U then evaluate B ⟨x,h⟩ g else 1

theorem evaluateOn_mem (g : GLr (X := space B) r U) {x : S} (h : x ∈ U) :
    evaluateOn B g x = evaluate B ⟨x,h⟩ g := dite_eq_left h

theorem continuous_value (a : B.ring U) : Continuous a.val := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨V,hx,k,f,hf⟩ := a.property x
  have hc : ContinuousAt f x.val := B.cont (hf ⟨x.val,hx⟩).1
  have hk : ContinuousAt (f ∘ (Subtype.val : U → S)) x :=
    hc.comp (f := (Subtype.val : U → S)) (x := x) continuous_subtypeVal.continuousAt
  apply hk.congr_of_eventuallyEq
  filter_upwards [continuous_subtypeVal.continuousAt (x := x) (V.isOpen.mem_nhds hx)]
    with y hy
  exact (hf ⟨y.val,hy⟩).2.symm

theorem continuous_evaluate (g : GLr (X := space B) r U) :
    Continuous (fun x : U ↦ evaluate B x g) := by
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_matrix (fun i j ↦ continuous_value (B := B) (U := U) (g.val i j))
  · change Continuous (fun x : U ↦ ((evaluate B x g)⁻¹).val)
    simp only [← map_inv]
    exact continuous_matrix (fun i j ↦ continuous_value (B := B) (U := U) (g.inv i j))

theorem continuousOn_evaluateOn (g : GLr (X := space B) r U) :
    ContinuousOn (evaluateOn B g) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_evaluate g).congr (fun x ↦ (evaluateOn_mem g x.property).symm)

end ANNS.ChapterII.Ringed.GeometricDescent
