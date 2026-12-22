module

public import ANNSUedaBridge.SteinShrinking

/-! # ANNS IV.1.41. Continuous Čech differential on a finite cover. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions
namespace Panels
open ANNS.ChapterII.OrderedCech
open scoped Panels Functions
variable (D : Panels C)

/-- Ordinary 0-cochains, with the product of the compact-open topologies. -/
abbrev Vertices := ∀ i,space (D.patch i)

def vertexAt (i : Fin D.size) : D.Vertices →L[ℂ] space (D.patch i) :=
  { toFun b := b i, map_add' _ _ := rfl, map_smul' _ _ := rfl, cont := continuous_apply i }

def subtractLinear {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    (a b : E →L[ℂ] F) : E →L[ℂ] F := a - b

def arrow (i j : Fin D.size) : D.Vertices →L[ℂ] space (D.patch i ⊓ D.patch j) := by
  let a : D.Vertices →L[ℂ] space (D.patch i ⊓ D.patch j) :=
    (restrictMap (show D.patch i ⊓ D.patch j ≤ D.patch j from inf_le_right)).comp (D.vertexAt j)
  let b : D.Vertices →L[ℂ] space (D.patch i ⊓ D.patch j) :=
    (restrictMap (show D.patch i ⊓ D.patch j ≤ D.patch i from inf_le_left)).comp (D.vertexAt i)
  exact subtractLinear (E := D.Vertices) (F := ↥(space (D.patch i ⊓ D.patch j))) a b

theorem arrow_at (b : D.Vertices) (i j : Fin D.size) (hi : x ∈ D.patch i) (hj : x ∈ D.patch j) :
    ev (U := D.patch i ⊓ D.patch j) x ⟨hi,hj⟩ (D.arrow i j b) = ev x hj (b j) - ev x hi (b i) :=
  map_sub (ev (U := D.patch i ⊓ D.patch j) x ⟨hi,hj⟩)
    (restrictMap inf_le_right (b j)) (restrictMap inf_le_left (b i))

def boundary : D.Vertices →L[ℂ] D.cycles := by
  let f : D.Vertices →L[ℂ] D.Edges := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun j => D.arrow i j
  refine f.codRestrict D.cycles ?_
  intro b i j k x hi hj hk
  change ev (U := D.patch i ⊓ D.patch j) x ⟨hi,hj⟩ (D.arrow i j b) +
    ev (U := D.patch j ⊓ D.patch k) x ⟨hj,hk⟩ (D.arrow j k b) =
    ev (U := D.patch i ⊓ D.patch k) x ⟨hi,hk⟩ (D.arrow i k b)
  rw [arrow_at _ _ _ _ hi hj,arrow_at _ _ _ _ hj hk,arrow_at _ _ _ _ hi hk]
  abel

theorem boundary_at (b : D.Vertices) (i j : Fin D.size) (hi : x ∈ D.patch i)
    (hj : x ∈ D.patch j) :
    D.atPoint i j x hi hj (D.boundary b).val = ev x hj (b j) - ev x hi (b i) :=
  D.arrow_at b i j hi hj

theorem ext_cycles {u v : D.cycles}
    (h : ∀ i j x (hi : x ∈ D.patch i) (hj : x ∈ D.patch j),
      D.atPoint i j x hi hj u.val = D.atPoint i j x hi hj v.val) : u = v := by
  apply Subtype.ext
  funext i j
  apply Subtype.ext
  ext y
  exact h i j y y.property.1 y.property.2

end Panels

end
end ANNS.ChapterIV.JetTopology
