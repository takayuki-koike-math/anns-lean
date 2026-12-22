module

public import ANNS.ChapterIII.EllipticVariationAtlas

/-! # ANNS Exercise III.1. Projection and lattice change on the intrinsic tangent bundle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function Metric TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.EllipticVariation

open ComplexGeometry ComplexTangent ANNS
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

variable {u v : Pair} {t z : ℂ}

variable {x y w : Total} {p q : Torus} {a : H 2}

open AnalyticGeometry.Adjunction HolBundle HolBundle.Presentation
open scoped Bundle Manifold

abbrev TX := Tangent.bundle pure
abbrev TB := Tangent.bundle param_pure

/-- The ordinary complex manifold differential, via the general chart lemma
from the adjunction formula. -/
abbrev push (x : Total) : TX.V x →ₗ[ℂ] TB.V (project x) :=
  inclusionMap (X:=TopCat.of base) (Y:=TopCat.of Total) param_pure pure project x

theorem push_read (hy : x ∈ (coords y.2).source) (b : base) (v : TX.V x) :
    TB.data.read b (project x) (push x v) = first (TX.data.read y x v) := by
  have h := inclusion_coord (X:=TopCat.of base) (Y:=TopCat.of Total)
    (p:=y) (y:=x) (q:=b) param_pure pure project regular hy (base_source _) v
  have e : mapD (X:=TopCat.of base) (Y:=TopCat.of Total)
      param_pure pure project y b x = first :=
    ((project_eq y.2 x).fderiv_eq (𝕜:=ℂ)).trans first.fderiv
  rw [e] at h
  exact h

theorem read_change (hy : x ∈ (coords y.2).source) (hw : x ∈ (coords w.2).source)
    (v : TX.V x) :
    TX.data.read w x v = shift (offset y.2 w.2 x) (TX.data.read y x v) := by
  have e : pure.velocity y w x = shift (offset y.2 w.2 x) :=
    ((coord_change hy hw).fderiv_eq (𝕜:=ℂ)).trans (affine_derivative _ _)
  rw [← e,← Tangent.coordinate pure y w hy hw,
    TX.data.transition_apply (i:=w) (j:=y) hw hy,TX.data.write_read (i:=y) hy]

theorem submersion (x : Total) : Surjective (push x) := by
  intro v
  let c := TB.data.read center (project x) v 0
  let u : H 2 := ![c,0]
  refine ⟨TX.data.write x x u,?_⟩
  have h : x ∈ TX.data.U x := coord_mem _
  have l : project x ∈ TB.data.U center := base_source _
  have he : TB.data.read center (project x) (push x (TX.data.write x x u)) =
      TB.data.read center (project x) v := by
    rw [push_read (y:=x) (coord_mem x),TX.data.read_write h]
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [← TB.data.write_read l (push x _),he,TB.data.write_read l]

end ANNS.ChapterIII.EllipticVariation
