module

public import ANNS.ChapterIII.CollarGerm

/-! # ANNS III.2.158. Smooth one-parameter families near time zero -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1480000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Collar

open Set Filter Metric ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open Oka.Stein Oka.Grauert
open ANNS.ChapterIII.Bumping.Support
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {K : Set X} {U W : Opens X} {v : X → ℝ}
    {p : X} {a b : Coordinate A}
variable {P Q : X × ℝ → X}

abbrev frame (a : Coordinate A) : OpenPartialHomeomorph (X × ℝ) (H a.dim × ℝ) :=
  a.e.prod (OpenPartialHomeomorph.refl ℝ)

def model (a : Coordinate A) (P : X × ℝ → X) : H a.dim × ℝ → H a.dim :=
  a.e ∘ P ∘ (frame a).symm

/-- A family starting at the identity. Only the germ at time zero
    matters and no chart of fixed dimension is chosen on the manifold. -/
structure Motion (A : Functions X) (P : X × ℝ → X) : Prop where
  start : ∀ x, P (x,0) = x
  cont : ∀ x, ContinuousAt P (x,0)
  local_smooth : ∀ (a : Coordinate A) x, x ∈ a.e.source →
    Germ (model a P) (a.e x,0)

def follow (Q P : X × ℝ → X) (u : X × ℝ) := Q (P u,u.2)

namespace Motion

theorem zero (A : Functions X) : Motion A Prod.fst := by
  refine ⟨fun _ => rfl,fun _ => continuousAt_fst,?_⟩
  intro a x i
  apply (Germ.of_smooth (f := Prod.fst) contDiff_fst).congr
  filter_upwards [continuousAt_fst.eventually
    (a.e.eventually_right_inverse (a.e.map_source i))] with z hz
  exact hz

theorem tendsto (h : Motion A P) (x : X) : Tendsto P (𝓝 (x,0)) (𝓝 x) := by
  simpa only [h.start] using (h.cont x).tendsto

theorem model_zero (h : Motion A P) {z : H a.dim} (i : z ∈ a.e.target) :
    model a P (z,0) = z := by
  change a.e (P (a.e.symm z,0)) = z
  rw [h.start,a.e.right_inv i]

theorem model_tendsto (h : Motion A P) (i : p ∈ a.e.source) :
    Tendsto (P ∘ (frame a).symm) (𝓝 (a.e p,0)) (𝓝 p) :=
  (h.tendsto p).comp ((frame a).tendsto_symm (x := (p,0)) ⟨i,trivial⟩)

theorem model_inside (h : Motion A P) (i : p ∈ a.e.source) :
    ∀ᶠ z in 𝓝 (a.e p,0), a.e.symm (model a P z) = P ((frame a).symm z) :=
  (h.model_tendsto i).eventually (a.e.eventually_left_inverse i)

theorem model_follow (h : Motion A P) (i : p ∈ a.e.source) (Q : X × ℝ → X) :
    model a (follow Q P) =ᶠ[𝓝 (a.e p,0)]
      model a Q ∘ fun z => (model a P z,z.2) := by
  filter_upwards [h.model_inside i] with z hz
  exact congrArg (fun x => a.e (Q (x,z.2))) hz.symm

theorem comp (l : Motion A Q) (h : Motion A P) : Motion A (follow Q P) := by
  refine ⟨fun x => by rw [follow,h.start,l.start],?_,?_⟩
  · intro x
    have j : ContinuousAt (fun z => (P z,z.2)) (x,(0:ℝ)) :=
      (h.cont _).prodMk continuousAt_snd
    exact (l.cont x).comp_of_eq j (Prod.ext (h.start x) rfl)
  intro a x i
  have k := (h.local_smooth a x i).pair (Germ.of_smooth contDiff_snd)
  exact ((l.local_smooth a x i).comp_eq k
    (Prod.ext (h.model_zero (a.e.map_source i)) rfl)).congr (h.model_follow i Q)

end Motion

end ANNS.ChapterIII.Bumping.Collar
