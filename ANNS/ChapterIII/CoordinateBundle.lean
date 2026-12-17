module

public import ANNS.ChapterIII.BundlePretriv
public import ANNS.ChapterIII.BundleRecovery

/-! # ANNS III.2.11–13. The prescribed fiber family with the induced holomorphic bundle structure -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]

namespace Coordinates

variable (c : Coordinates A V r)

def bundle :
    letI := c.topology
    Presentation A V r := by
  letI := c.topology
  have cov : ∀ x, ∃ i, x ∈ (c.triv i).baseSet := c.cover
  exact {
    I := c.I
    total := BundleAtlas.atlas A (plain r) c.triv cov c.hol
    e := c.triv
    cover := c.cover
    linear := c.linear
    hol := fun i ↦ ⟨fun _ hz ↦ BundleAtlas.trivialization _ _ _ cov c.hol i hz,
      fun _ hw ↦ BundleAtlas.trivialization_inv _ _ _ cov c.hol i hw⟩ }

def object : Object A r where
  V := V
  top := c.topology
  data := c.bundle

theorem read_eq {i : c.I} (hi : x ∈ c.U i) (v : V x) :
    c.object.data.read i x v = c.read i x v :=
  c.object.data.read_apply (i := i) hi v

theorem write_eq {i : c.I} (hi : x ∈ c.U i) (v : H r) :
    c.object.data.write i x v = c.write i x v := by
  apply (c.left i x hi).injective
  rw [c.right i x hi,← c.read_eq hi,c.object.data.read_write (i := i) hi]

theorem good_iff {i : c.I} (hi : x ∈ c.U i) {f : ∀ x, V x} :
    c.object.data.Good f x ↔ A.Good (fun z ↦ c.read i z (f z)) x := by
  rw [c.object.data.good_iff (i := i) hi]
  have he : (fun z ↦ c.object.data.read i z (f z)) =ᶠ[𝓝 x] fun z ↦ c.read i z (f z) :=
    ((c.U i).isOpen.eventually_mem hi).mono fun _ h ↦ c.read_eq (i := i) h _
  exact ⟨fun h ↦ h.congr he,fun h ↦ h.congr he.symm⟩

end Coordinates

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
