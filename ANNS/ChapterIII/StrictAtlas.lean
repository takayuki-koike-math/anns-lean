module

public import ANNS.ChapterIII.StrictPull
public import ANNS.ChapterIII.PshAtlas
public import ANNS.ChapterIII.HolomorphicImmersion

/-! # ANNS III.2.85. Chart independence and the immersion rule on manifolds of arbitrary local dimension. -/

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

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open Plurisubharmonic.Strict

def StrictIn (a : Chart X) (u : X → WithBot ℝ) (x : X) : Prop :=
  StrictAt (u ∘ a.e.symm) (a.e x)

def StrictPshAt (A : Atlas X) (u : X → WithBot ℝ) (x : X) : Prop :=
  StrictIn (A.chart x) u x

def StrictPshOn (A : Atlas X) (u : X → WithBot ℝ) (U : Set X) : Prop :=
  ∀ x ∈ U,A.StrictPshAt u x

theorem StrictIn.comp (hv : StrictIn b v (F x)) (hf : Chart.RegularAt a b F x)
    (hi : Function.Injective (a.deriv b F x))
    (ha : x ∈ a.e.source) (hb : F x ∈ b.e.source) : StrictIn a (v ∘ F) x := by
  have hh : StrictAt (v ∘ b.e.symm) (Chart.coord a b F (a.e x)) := by
    rw [Chart.coord_at ha]
    exact hv
  refine (hh.pull hf.2 hi).congr ?_
  filter_upwards [(a.e.tendsto_symm ha).eventually
    (hf.1.eventually (b.e.eventually_left_inverse hb))] with z hz
  exact congrArg v hz

theorem StrictPshAt.comp (hv : B.StrictPshAt v (F x)) (hf : A.ImmersionAt B F x) :
    A.StrictPshAt (v ∘ F) x :=
  StrictIn.comp hv hf.1 hf.2 (A.mem _) (B.mem _)

theorem StrictPshOn.comp {W : Set Y} (hv : B.StrictPshOn v W) (hf : A.Immersion B F)
    (hm : MapsTo F U W) : A.StrictPshOn (v ∘ F) U :=
  fun x hx ↦ (hv _ (hm hx)).comp (hf x)

theorem strict_chart_iff (ha : A.Admits a) (hx : x ∈ a.e.source) :
    A.StrictPshAt u x ↔ StrictIn a u x := by
  have h := (ha x hx).1
  have g := (ha x hx).2
  have he : id ∘ id =ᶠ[𝓝 x] id := EventuallyEq.rfl
  exact ⟨fun h' ↦ StrictIn.comp h' g
      (Chart.deriv_left_inverse g h hx (A.mem x) he).injective hx (A.mem x),
    fun h' ↦ h'.comp h (Chart.deriv_left_inverse h g (A.mem x) hx he).injective (A.mem x) hx⟩

theorem strict_coords (ha : A.Admits a) (h : A.StrictPshOn u U) :
    StrictOn (coordsOn a U) (u ∘ a.e.symm) := by
  intro z hz
  have he := (strict_chart_iff ha (a.e.map_target hz.1)).mp (h _ hz.2)
  unfold StrictIn at he
  rwa [a.e.right_inv hz.1] at he

theorem strict_cover :
    A.StrictPshOn u U ↔ ∀ x ∈ U,∃ a : Chart X,A.Admits a ∧ x ∈ a.e.source ∧
      StrictOn (coordsOn a U) (u ∘ a.e.symm) := by
  refine ⟨fun h x _ ↦ ⟨_,A.admits_chart x,A.mem x,strict_coords (A.admits_chart x) h⟩,?_⟩
  intro h x hx
  obtain ⟨a,ha,hs,hp⟩ := h x hx
  exact (strict_chart_iff ha hs).mpr (hp _ (mem_coords hs hx))

theorem StrictPshAt.psh (hu : A.StrictPshAt u x) : A.PshAt u x := by
  obtain ⟨D,ho,hx,ε,he,h⟩ := hu
  refine ⟨D,ho,hx,StrictOn.psh (fun _ hy ↦ ⟨D,ho,hy,ε,he,h⟩)⟩

theorem StrictPshOn.psh (hu : A.StrictPshOn u U) : A.PshOn u U :=
  fun x hx ↦ (hu x hx).psh

end Atlas

end ANNS.ChapterIII.ComplexGeometry
