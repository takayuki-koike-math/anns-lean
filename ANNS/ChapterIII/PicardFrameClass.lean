module

public import ANNS.ChapterIII.PicardContinuousAtlas
public import ANNS.ChapterIII.RealChernClass
public import ANNS.ChapterIII.LinePicard
public import ANNS.ChapterIII.BundleBaseChange

/-! # ANNS III.2.137. Comparison with the frame cocycle used in III.2.22 and III.2.131 -/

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

namespace Picard
open ANNS.LineClass (Exp period period_ne)
open Function
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4600
set_option maxHeartbeats 1800000

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
open Potentials.FlatLines (hol UnitSec toUnit ScalarGerms scalar_section scalar_ext)
set_option synthInstance.maxHeartbeats 260000

namespace Manifold
open HolBundle HolBundle.Presentation Matrix GeometricDescent
open scoped Bundle Matrix ANNS.CousinData.Vector
variable {X : Type} [TopologicalSpace X] {A : Atlas X} (L : HolBundle.Object A 1)
    (h : IsComplexSpace A.object)

def index (x : X) := (L.data.cover x).choose

def localDisplay (x : X) : L.data.Display :=
  L.data.display (A.chart x) (A.admits_chart x) (L.data.localFrame (index L x))

def refinement : ANNS.CousinData.Change (cocycle h L.data.frames.line.atlas)
    L.data.frameCocycle X where
  W x := (localDisplay L x).base.carrier
  opened x := (localDisplay L x).base.isOpen
  cover x := ⟨x,A.mem x,(L.data.cover x).choose_spec⟩
  l := index L
  r := localDisplay L
  left x := (localDisplay L x).valid
  right _ := Set.Subset.rfl
  ψ _ _ := 1
  cont _ := continuousOn_const

theorem transition_frame (x y p : X)
    (hx : p ∈ (localDisplay L x).base) (hy : p ∈ (localDisplay L y).base) :
    (cocycle h L.data.frames.line.atlas).transition (index L x) (index L y) p =
      (localDisplay L x).transitionUnit (localDisplay L y) p := by
  let i := index L x
  let j := index L y
  let v : ↥(L.data.U i ⊓ L.data.U j) := ⟨p,hx.2,hy.2⟩
  apply Units.ext
  rw [transition h _ _ _ _ hx.2 hy.2,Display.unit_value _ _ hx hy]
  refine (Atlas.value _ v).trans ?_
  refine (Line.cech_transition L i j inf_le_left inf_le_right v).trans ?_
  change (L.data.transition i j p).val 0 0 =
    (L.data.localFrame i).read p ((L.data.localFrame j).write p (Pi.single 0 1)) 0
  rw [L.data.read_localFrame hx.2,L.data.write_localFrame hy.2,← L.data.transition_apply hx.2 hy.2,
    mulVec_single_one]
  rfl

theorem gauge : ANNS.CousinData.GaugeRelated (cocycle h L.data.frames.line.atlas)
    L.data.frameCocycle := by
  refine ⟨refinement L h,?_⟩
  intro x y p hx hy
  change (1:ℂˣ) * (cocycle h L.data.frames.line.atlas).transition (index L x) (index L y) p *
    (1:ℂˣ)⁻¹ = (localDisplay L x).transitionUnit (localDisplay L y) p
  rw [one_mul,inv_one,mul_one]
  exact transition_frame L h x y p hx hy

theorem c1_eq [T2Space X] [ParacompactSpace X] :
    c1 h (Line.cl L) = HolBundle.Presentation.c1 (X:=TopCat.of X) L.data := by
  let _ : T2Space A.object.space := (inferInstance : T2Space X)
  let _ : ParacompactSpace A.object.space := (inferInstance : ParacompactSpace X)
  refine (c1_presentation h L.data.frames.line.atlas (Line.cech_apply L)).trans ?_
  exact (ContinuousAtlas.chern_eq_iff_gauge (X:=TopCat.of X) _ _).mpr (gauge L h)
end Manifold

end Picard

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
