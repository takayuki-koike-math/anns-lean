module

public import ANNS.ChapterII.ConvexGoodCharts
public import ANNS.ChapterII.CechGlobalCoefficients

/-! # II.3.81. The case of normed domains without choosing a triangulation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.Integral

universe u v

variable {X Y : TopCat.{u}} {ι : Type u} {U : ι → Opens X} {n : ℕ}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

open CategoryTheory.Abelian ANNS.Integral.SimplicialCochains ANNS.SmallSingular
attribute [local instance] has_ext

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : Topology.IsOpenEmbedding f)

def ballChoice : {V : X → Opens X // iSup V = ⊤ ∧ Good V} := by
  let D : Cover X := Classical.arbitrary _
  have h := ball_refinement hf D
  exact ⟨h.choose,h.choose_spec.choose_spec.2.2.1,h.choose_spec.choose_spec.2.2.2.1⟩

def ballSheaf (G : Type u) [AddCommGroup G] (n : ℕ) :
    Hs (GX X G) n ≃+ ANNS.AlgebraicTopology.SingularCohomology X G n :=
  sheafToSingular (ballChoice hf).property.2
    (leray_of_openEmbedding hf G (ballChoice hf).property.1 (ballChoice hf).property.2) n

theorem ballSheaf_natural (φ : F →ₗ[ℤ] G) (x : Hs (GX X F) n) :
    ballSheaf hf G n (Sheaf.H.map (coefficient X φ) n x) =
      ordinaryCoefficientMap (singular X) φ n (ballSheaf hf F n x) :=
  sheafToSingular_natural (ballChoice hf).property.2
    (leray_of_openEmbedding hf F (ballChoice hf).property.1 (ballChoice hf).property.2)
    (leray_of_openEmbedding hf G (ballChoice hf).property.1 (ballChoice hf).property.2) φ x

def ballGlobal (G : Type u) [AddCommGroup G] (n : ℕ) :
    Global (GX X G) n ≃+ ANNS.AlgebraicTopology.SingularCohomology X G n := by
  let : MetrizableSpace X := hf.isEmbedding.metrizableSpace
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact (proposition_3_81_global X G n).trans (ballSheaf hf G n)

theorem ballGlobal_natural (φ : F →ₗ[ℤ] G) (x : Global (GX X F) n) :
    ballGlobal hf G n (globalCoeff (coefficient X φ) n x) =
      ordinaryCoefficientMap (singular X) φ n (ballGlobal hf F n x) := by
  change ballSheaf hf G n (globalMap (GX X G) n _) = _
  rw [global_natural,ballSheaf_natural]
  rfl

def normedOpenSheaf (W : Opens E) (G : Type v) [AddCommGroup G] (n : ℕ) :
    Hs (GX (TopCat.of W) G) n ≃+ ANNS.AlgebraicTopology.SingularCohomology W G n :=
  ballSheaf (X := TopCat.of W) W.isOpen.isOpenEmbedding_subtypeVal G n

def normedOpenGlobal (W : Opens E) (G : Type v) [AddCommGroup G] (n : ℕ) :
    Global (GX (TopCat.of W) G) n ≃+ ANNS.AlgebraicTopology.SingularCohomology W G n :=
  ballGlobal (X := TopCat.of W) W.isOpen.isOpenEmbedding_subtypeVal G n

end ANNS.ChapterII.OrderedCech.TopologicalComparison
