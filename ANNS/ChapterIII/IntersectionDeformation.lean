module

public import ANNS.ChapterIII.IntersectionNumber
public import ANNS.ChapterIII.IntersectionChern
public import ANNS.ChapterIII.AtlasContractible

/-! # ANNS III.2.142. A continuous family on the cylinder gives equal intersection numbers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open ContinuousAtlas (pullLines pullLines_homotopic)
open scoped ContinuousAtlas
variable (h : IsComplexManifold R) {L M : Picard.Classes R}

theorem line_deformation {X : TopCat.{0}} [T2Space X] [ParacompactSpace X]
    {f g : R.space.toTopCat ⟶ X} (H : TopCat.Homotopy f g) (U : ANNS.LineClass.Lines X)
    (hl : Picard.forget (example_2_31_i h) L = pullLines f U)
    (hm : Picard.forget (example_2_31_i h) M = pullLines g U) :
    Picard.forget (example_2_31_i h) L = Picard.forget (example_2_31_i h) M := by
  let _ := h.hausdorff
  let _ := h.countable
  let _ := remark_2_30 (example_2_31_i h)
  rw [hl,hm,pullLines_homotopic h.chart.atlas.locally_contractible H]

abbrev cylinder (R : LocRingSpC) := TopCat.of (R.space × unitInterval)

def sliceAt (R : LocRingSpC) (t : unitInterval) : R.space.toTopCat ⟶ cylinder R :=
  TopCat.ofHom ⟨fun x => (x,t),continuous_id.prodMk continuous_const⟩

def slices (R : LocRingSpC) : TopCat.Homotopy (sliceAt R 0) (sliceAt R 1) where
  toFun w := (w.2,w.1)
  continuous_toFun := continuous_snd.prodMk continuous_fst
  map_zero_left _ := rfl
  map_one_left _ := rfl

theorem deformation_invariance (c : Curve R Z) (b : PureDim R 2) (r : Sources R Z)
    (U : ANNS.LineClass.Lines (cylinder R))
    (hl : Picard.forget (example_2_31_i h) L = pullLines (sliceAt R 0) U)
    (hm : Picard.forget (example_2_31_i h) M = pullLines (sliceAt R 1) U) :
    number c h b r L = number c h b r M := by
  let _ := h.hausdorff
  let _ := h.countable
  let _ := remark_2_30 (example_2_31_i h)
  let _ : T2Space (cylinder R) := inferInstanceAs (T2Space (R.space × unitInterval))
  let _ : ParacompactSpace (cylinder R) := inferInstanceAs (ParacompactSpace (R.space × unitInterval))
  exact topological_invariant (example_2_31_i h) _ (line_deformation h (slices R) U hl hm)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection