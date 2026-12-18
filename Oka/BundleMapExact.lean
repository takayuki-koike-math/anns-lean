module

public import Oka.BundleMapStalk
public import Oka.RegularSource
public import Oka.StalkFlat

/-! Exactness of arbitrary pullback along a sequence with flat quotient, and freeness of the kernel. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.BundleMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 330000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Tensor StalkRing LocalRank
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {C : ShortComplex (SheafOfModules.{0} Y.R)}

theorem pull_injective (k : Z ⟶ Y) (z : Z) (v : P ⟶ Q)
    (a : let _ := (k.stalkMap z).toAlgebra
         Function.Injective ((homAt v (k.base z)).lTensor (Z.LocalRing z))) :
    Function.Injective (morph Z.scalars z ((pull k).map v)) := by
  let _ := (k.stalkMap z).toAlgebra
  intro x y h
  obtain ⟨r,rfl⟩ := (scalarExtension k z P).surjective x
  obtain ⟨s,rfl⟩ := (scalarExtension k z P).surjective y
  exact congrArg (scalarExtension k z P) (a ((scalarExtension k z Q).injective
    ((natural k z v r).symm.trans (h.trans (natural k z v s)))))

theorem pull_short (k : Z ⟶ Y) (s : C.ShortExact)
    (a : ∀ z, LocalRank.FlatAt Y.T Y.scalars C.X₃ (k.base z)) :
    (C.map (pull k)).ShortExact := by
  have := s.mono_f
  have := s.epi_g
  obtain ⟨e,t⟩ := TopDegree.pull_exact k C s.exact
  have : Mono (C.map (pull k)).f := by
    apply (RegularSequence.monic Z.scalars _).mpr
    intro z
    apply pull_injective k z C.f
    intro alg
    let _ : Module.Flat (Y.LocalRing (k.base z)) (G Y.scalars C.X₃ (k.base z)) := a z
    exact Perfect.pure_of_flat (homAt C.f (k.base z)) (homAt C.g (k.base z))
      (ComplexStalk.injective _ _ _) (ComplexStalk.onto _ _ _)
      (ComplexStalk.exact _ _ s.exact) _
  exact ⟨e⟩

theorem free_left (s : C.ShortExact) (c : C.X₁.IsFiniteType)
    (b : FreeAt Y.scalars C.X₂ y) (a : FreeAt Y.scalars C.X₃ y) :
    FreeAt Y.scalars C.X₁ y := by
  have := s.mono_f
  have := s.epi_g
  let _ := StalkModule.finite Y.scalars C.X₁ y c
  let _ : Module.Free (Y.LocalRing y) (G Y.scalars C.X₂ y) := b
  let _ : Module.Free (Y.LocalRing y) (G Y.scalars C.X₃ y) := a
  let _ := Perfect.flat_of_kernel (homAt C.f y) (homAt C.g y)
    (ComplexStalk.injective _ _ _) (ComplexStalk.onto _ _ _) (ComplexStalk.exact _ _ s.exact)
  exact Module.free_of_flat_of_isLocalRing
end Oka.Grauert.AnalyticSpace.BundleMap
