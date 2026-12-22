module

public import ANNS.ChapterIII.ExceptionalDefinition
public import ANNS.ChapterIII.ProjectionCharts
public import ANNS.ChapterIII.OkaModelValues

/-! # ANNS III.2.187. Extension of the local contraction to the whole manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1470000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Contraction SteinFactorization
variable {f : R ⟶ T} {A B Z : Set R.space} {U V : Opens R.space}
variable (h : IsComplexSpace R)

open Oka.Grauert.AnalyticSpace

/-- The two ways of taking the reduction give the same evaluation.
    The change of presentation acts by the identity on the original sheaf. -/
def present (X : Oka.Grauert.AnalyticSpace) :
    X ⟶ OkaSpace.analytic (OkaSpace.complex X) :=
  ofValues (𝟙 _) (𝟙 X.R)
    (fun P s z => (OkaSpace.section_value X z s).symm.trans
      (ThickModel.value_eq (R := OkaSpace.object X) (U := P) z s (OkaSpace.complex X)).symm)
    (fun _ => rfl)

theorem present_projection (X : Oka.Grauert.AnalyticSpace) :
    SteinProjection (present X) :=
  ⟨isProperMap_id,inferInstanceAs (IsIso (𝟙 X.R))⟩

variable {g : R.restrict U ⟶ T} (d : IsContraction g)

include d h in
theorem nontrivial (x y : U) (e : g.val.base x = g.val.base y) (n : x ≠ y) :
    x ∈ exceptional g := by
  let k := open_complex h U
  let := k.hausdorff
  intro l
  have a : g.val.base ⁻¹' {g.val.base x} ⊆ {x} :=
    isolated_in_connected (D := (R.restrict U).space) (d.connected k _).2 l rfl
      (.of_forall fun _ t => t)
  exact n ((show y = x from a e.symm).symm)

include d h in
/-- A global projection with the prescribed equivalence relation on points. -/
theorem extend :
    ∃ (S : LocRingSpC) (k : IsComplexSpace S) (f : R ⟶ S),
      SteinProjection (OkaSpace.holomorphic h k f) ∧
      ∀ x y : R.space, f.val.base x = f.val.base y ↔ x = y ∨
        ∃ (i : x ∈ U) (j : y ∈ U), g.val.base ⟨x,i⟩ = g.val.base ⟨y,j⟩ := by
  let X := OkaSpace.analytic h
  let Z := OpenPart.space (X := X) U
  let K := OkaSpace.analytic d.complex
  let q : Z ⟶ K := present Z ≫ OkaSpace.holomorphic (open_complex h U) d.complex g
  have t : SteinProjection q :=
    (present_projection Z).comp (d.projection (open_complex h U))
  have a : PatchQuotient.Supported (V := U) (Y := K) q.base :=
    ⟨t.proper.continuous,exceptional g,d.compact,nontrivial h d⟩
  obtain ⟨Y,l,p,w⟩ := ProjectionCharts.extend (X := X) (V := U) q t a
  exact ⟨OkaSpace.object Y,OkaSpace.complex Y,OkaSpace.map l,
    ⟨p.proper,p.structure_iso⟩,w⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional
