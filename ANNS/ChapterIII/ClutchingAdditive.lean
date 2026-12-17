module

public import ANNS.ChapterIII.ClutchingChern

/-! # ANNS III.2.25. Additivity of the clutching class and its classification by the annular winding -/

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


theorem transition_mul (g k : WindMap) {i j : Fin 2} {x : Space 1}
    (hi : x ∈ small i) (hj : x ∈ small j) :
    (clutch (g*k)).transition i j x = (clutch g).transition i j x * (clutch k).transition i j x := by
  by_cases h : i = j
  · subst j
    rw [(clutch _).transition_self _ hi,(clutch g).transition_self _ hi,
      (clutch k).transition_self _ hi,mul_one]
  have hx : x ∈ overlap := overlap_le h ⟨hi,hj⟩
  have e (u : Fin 2) : branch 1 (g*k) u x = branch 1 g u x * branch 1 k u x := by
    by_cases hu : u = 1
    · simp [branch,hu,onOverlap,hx]
    · simp [branch,hu]
  change branch 1 (g*k) i x / branch 1 (g*k) j x =
    (branch 1 g i x / branch 1 g j x) * (branch 1 k i x / branch 1 k j x)
  rw [e,e,mul_div_mul_comm]

abbrev edge (g : WindMap) : A (units Line) W 1 := edges (X := Line) (clutch g)

theorem edge_closed (g : WindMap) : d (units Line) W 1 (edge g) = 0 :=
  ContinuousAtlas.closed (X := Line) (clutch g)

theorem edge_mul (g k : WindMap) : edge (g*k) = edge g + edge k := by
  funext t
  apply Subtype.ext
  funext x
  exact congrArg Additive.ofMul (transition_mul g k (i := t 0) (j := t 1) (x := x.val)
    (x.property 0) (x.property 1))

theorem total_W : iSup W = ⊤ := total (X := Line) (clutch 1)

theorem classOf_eq (g : WindMap) : classOf g = firstChern total_W (edge g) (edge_closed g) := rfl

theorem classOf_mul (g k : WindMap) : classOf (g*k) = classOf g + classOf k := by
  rw [classOf_eq,classOf_eq,classOf_eq]
  unfold ExponentialSequence.firstChern
  rw [← map_add,← map_add,← cl_add]
  exact congrArg (fun z ↦ example_3_86 Line (leg (units Line).obj 1 total_W z))
    (cl_eq_mk _ _ _ _ (edge_mul g k))

theorem class_eq_iff (g k : WindMap) : classOf g = classOf k ↔ wind g = wind k := by
  have e := classOf_mul (g/k) k
  have f := wind_mul (g/k) k
  rw [div_mul_cancel] at e f
  rw [e,f,add_eq_right,add_eq_right,classOf_eq_zero_iff]


end LineDegree

end ANNS.ChapterIII.ComplexGeometry
