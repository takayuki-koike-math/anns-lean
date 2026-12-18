module

public import Oka.CurveFree
public import Oka.SteinRows
public import Oka.AtlasCoherence

/-! Global frames of the tuple sheaves and their ranks over a coordinate domain. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W Z : Opens Y} {p : Y} {I J L : Type}
variable {N M : SheafOfModules.{0} B.R}
variable (c : Coordinate B)
open ComplexStalk PowerBound Presentation
variable [Fintype I]


def standard (B : Functions Y) (I : Type) (j : I) : Sec (tuples B.R I) ⊤ :=
  Pi.single (M := fun _ : I => Coeff B.R ⊤) j (1 : Coeff B.R ⊤)

theorem combine_standard (i : V ≤ ⊤) (a : Row B.R I V) :
    combine (standard B I) i a = (show Sec (tuples B.R I) V from a) := by
  change (∑ j, a j • cut i (Pi.single (M := fun _ : I => Coeff B.R ⊤) j (1 : Coeff B.R ⊤))) = a
  funext u
  rw [Finset.sum_apply,Finset.sum_eq_single u]
  · simp [cut]
  · intro j _ hj
    simp [cut,Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

theorem standard_frame : Frame (standard B I) := by
  constructor
  · intro W i t x hx
    refine ⟨W,le_rfl,hx,(Submodule.mem_span_range_iff_exists_fun _).mpr
      ⟨(show Row B.R I W from t),?_⟩⟩
    rw [rst_id]
    exact combine_standard _ _
  intro W i a ha
  exact (combine_standard i a).symm.trans ha

theorem tuples_rank (p : Y) : size c (tuples B.R I) p = Fintype.card I :=
  (rank_criterion c (standard_frame (B := B) (I := I)).1).mp standard_frame p trivial

theorem tuples_injective (p : Y) : Function.Injective (mult c (tuples B.R I) p) :=
  injective_of_free c (r := Fintype.card I) ⟨⊤,trivial,I,inferInstance,standard B I,rfl,
    standard_frame⟩

include c in
theorem tuples_finite : Coherent B.R (tuples B.R I) := by
  let _ := c.model.embedding.t2Space
  let _ := c.embedding.locallyCompactSpace
  let _ := c.model.embedding.secondCountableTopology
  exact tuples_coherent (Atlas.coherent c.atlas)

end Oka.Grauert.Curve
