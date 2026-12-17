module

public import ANNS.ChapterIII.ComplexCoverings
public import ANNS.ChapterIII.ComplexLineAtlas
public import ANNS.ChapterIII.ProjectiveConnected
public import ANNS.ChapterIII.ProductAtlas

/-! # ANNS III.2.3(iv) and III.2.4. Curves, surfaces, and connectedness -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open LocRingSpC Atlas

variable {R S : LocRingSpC} {x y : R.space}

open scoped LinearAlgebra.Projectivization

def IsComplexCurve (R : LocRingSpC) : Prop := IsComplexManifold R ∧ PureDim R 1

def IsComplexSurface (R : LocRingSpC) : Prop := IsComplexManifold R ∧ PureDim R 2

def IsRiemannSurface (R : LocRingSpC) : Prop := IsComplexCurve R ∧ ConnectedSpace R.space

theorem Atlas.curve [T2Space X] [SecondCountableTopology X] {A : Atlas X} (h : A.Pure 1) :
    IsComplexCurve A.object := ⟨A.manifold,A.pure_iff.mpr h⟩

theorem Atlas.riemann [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    {A : Atlas X} (h : A.Pure 1) : IsRiemannSurface A.object :=
  ⟨Atlas.curve h,inferInstanceAs (ConnectedSpace X)⟩

def planeOpen (V : Opens ℂ) : Atlas V :=
  Lift.atlas line V.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph

theorem planeOpen_pure (V : Opens ℂ) : (planeOpen V).Pure 1 := Lift.pure _ _ line_pure

theorem riemann_domain (V : Opens ℂ) (h : IsConnected (V : Set ℂ)) :
    IsRiemannSurface (planeOpen V).object := by
  let := isConnected_iff_connectedSpace.mp h
  exact Atlas.riemann (planeOpen_pure V)

theorem riemann_cover [T2Space Y] [SecondCountableTopology X] [ConnectedSpace X] {B : Atlas Y}
    (hB : B.Pure 1) {p : X → Y} (hp : IsCoveringMap p) :
    IsRiemannSurface (Lift.atlas B hp.isLocalHomeomorph).object := by
  let := covering_hausdorff hp
  exact Atlas.riemann (Lift.pure B _ hB)

theorem riemann_sphere :
    IsRiemannSurface (ProjectiveAtlas.standard 1).object := by
  let := ProjectiveAtlas.countable (E := H (1+1))
  let := ProjectiveAtlas.standard_connected 1
  exact Atlas.riemann (ProjectiveAtlas.pure _)

theorem affine_projective (n m : ℕ) :
    IsComplexManifold ((plain n).prod (ProjectiveAtlas.standard m)).object ∧
      PureDim ((plain n).prod (ProjectiveAtlas.standard m)).object (n+m) := by
  let := ProjectiveAtlas.countable (E := H (m+1))
  exact example_2_3_product (fun _ ↦ rfl) (ProjectiveAtlas.pure _)

end ANNS.ChapterIII.ComplexGeometry
