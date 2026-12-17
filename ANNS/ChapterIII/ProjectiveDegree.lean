module

public import ANNS.ChapterIII.ClutchingGauge
public import ANNS.ChapterIII.ClutchingAdditive

/-! # ANNS III.2.25. Computing H² of the projective line from II.3.86 and Exercise II.2 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace LineDegree

open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ContinuousAtlas ExponentialSequence
attribute [local instance] OrderedCech.has_ext

variable {ι κ τ : Type}

open ProjectiveMetric ProjectiveMetric.Annuli AnnularExponential ANNS.LineClass


theorem class_surjective : Function.Surjective classOf := by
  intro z
  obtain ⟨y,rfl⟩ := (example_3_86 Line).surjective z
  obtain ⟨q,rfl⟩ := (dataEquiv Line ℂˣ).surjective y
  refine Quotient.inductionOn q ?_
  intro a
  exact ⟨(pairFrame a.data).transition,(pairFrame a.data).represent.symm⟩

def degreeMap : H2 →+ ℤ where
  toFun z := wind (class_surjective z).choose
  map_zero' := wind_zero _ (class_surjective 0).choose_spec
  map_add' x y := by
    rw [← wind_mul]
    apply (class_eq_iff _ _).mp
    rw [classOf_mul,(class_surjective x).choose_spec,(class_surjective y).choose_spec,
      (class_surjective (x+y)).choose_spec]

theorem degree_classOf (g : WindMap) : degreeMap (classOf g) = wind g :=
  (class_eq_iff _ g).mp (class_surjective (classOf g)).choose_spec

theorem degree_bijective : Function.Bijective degreeMap := by
  constructor
  · intro x y
    obtain ⟨g,rfl⟩ := class_surjective x
    obtain ⟨k,rfl⟩ := class_surjective y
    rw [degree_classOf,degree_classOf]
    exact (class_eq_iff g k).mpr
  · intro n
    refine ⟨n • classOf coordinateUnit,?_⟩
    rw [map_zsmul,degree_classOf,wind_coordinate,zsmul_eq_mul,mul_one,Int.cast_id]

/-- Integral degree. The positive generator uses z = Z⁰/Z¹ and e_w = z e_z. -/
def degree : H2 ≃+ ℤ := AddEquiv.ofBijective degreeMap degree_bijective

theorem degree_clutch (g : WindMap) : degree (classOf g) = wind g := degree_classOf g

theorem degree_frames {c : Data ι} (f : PairFrames c) :
    degree (ContinuousAtlas.chern (X := Line) c) = wind f.transition := by
  rw [f.represent,degree_clutch]

theorem degree_coordinate : degree (classOf coordinateUnit) = 1 :=
  (degree_clutch _).trans wind_coordinate


end LineDegree

end ANNS.ChapterIII.ComplexGeometry
