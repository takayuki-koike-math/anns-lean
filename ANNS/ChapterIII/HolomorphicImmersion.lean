module

public import ANNS.ChapterIII.ImmersionRetraction
public import ANNS.ChapterIII.AtlasFunctions

/-! # ANNS III.2.9. Holomorphic immersions, embeddings and proper embeddings -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

open Function Topology

variable {a : Chart X} {b : Chart Y}

def ImmersionAt (A : Atlas X) (B : Atlas Y) (F : X → Y) (x : X) : Prop :=
  A.RegularAt B F x ∧ Injective ((A.chart x).deriv (B.chart (F x)) F x)

def Immersion (A : Atlas X) (B : Atlas Y) (F : X → Y) : Prop :=
  ∀ x, A.ImmersionAt B F x

structure Embedding (A : Atlas X) (B : Atlas Y) (F : X → Y) : Prop where
  immersion : A.Immersion B F
  embedding : IsEmbedding F

structure ProperEmbedding (A : Atlas X) (B : Atlas Y) (F : X → Y) : Prop
    extends A.Embedding B F where
  proper : IsProperMap F

theorem Immersion.regular (hf : A.Immersion B F) : A.Regular B F := fun x ↦ (hf x).1

theorem ImmersionAt.retraction (hf : A.ImmersionAt B F x) :
    ∃ G : Y → X, B.RegularAt A G (F x) ∧ G ∘ F =ᶠ[𝓝 x] id := by
  obtain ⟨G,hg,he⟩ := Chart.local_left_inverse hf.1 (A.mem x) (B.mem (F x)) hf.2
  exact ⟨G,by unfold RegularAt; rw [show G (F x) = x from he.eq_of_nhds]; exact hg,he⟩

theorem left_inverse_iff (hf : A.RegularAt B F x) :
    A.ImmersionAt B F x ↔ ∃ G : Y → X, B.RegularAt A G (F x) ∧ G ∘ F =ᶠ[𝓝 x] id := by
  refine ⟨ImmersionAt.retraction,?_⟩
  rintro ⟨G,hg,he⟩
  unfold RegularAt at hg
  rw [show G (F x) = x from he.eq_of_nhds] at hg
  exact ⟨hf,(Chart.deriv_left_inverse hf hg (A.mem _) (B.mem _) he).injective⟩

theorem immersionAt_iff (hf : A.RegularAt B F x)
    (ha : A.Admits a) (hb : B.Admits b) (hx : x ∈ a.e.source) (hy : F x ∈ b.e.source) :
    A.ImmersionAt B F x ↔ Injective (a.deriv b F x) := by
  have hr := (coordinates ha hb hx hy).mp hf
  rw [left_inverse_iff hf]
  constructor
  · rintro ⟨G,hg,he⟩
    have hg' : G (F x) ∈ a.e.source := (show G (F x) = x from he.eq_of_nhds).symm ▸ hx
    exact (Chart.deriv_left_inverse hr ((coordinates hb ha hy hg').mp hg) hx hy he).injective
  · intro hi
    obtain ⟨G,hg,he⟩ := Chart.local_left_inverse hr hx hy hi
    have hg' : G (F x) ∈ a.e.source := (show G (F x) = x from he.eq_of_nhds).symm ▸ hx
    exact ⟨G,(coordinates hb ha hy hg').mpr hg,he⟩

theorem ImmersionAt.comp (hg : B.ImmersionAt C G (F x)) (hf : A.ImmersionAt B F x) :
    A.ImmersionAt C (G ∘ F) x := by
  refine ⟨hg.1.comp hf.1,?_⟩
  change Injective ((A.chart x).deriv (C.chart (G (F x))) (G ∘ F) x)
  rw [Chart.deriv_comp hg.1 hf.1 (A.mem x) (B.mem _)]
  exact hg.2.comp hf.2

theorem Immersion.comp (hg : B.Immersion C G) (hf : A.Immersion B F) :
    A.Immersion C (G ∘ F) := fun x ↦ (hg _).comp (hf x)

end Atlas

end ANNS.ChapterIII.ComplexGeometry
