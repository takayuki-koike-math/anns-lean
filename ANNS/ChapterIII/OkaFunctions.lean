module

public import ANNS.ChapterIII.DomainComparison
public import Oka.SteinSpace

/-! # ANNS III.2.8. The very same ring sheaf as a reduced system of functions in Oka -/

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

open Oka

variable {U V W : Opens X} {S : Set X}

abbrev oka (A : Atlas X) : Oka.Stein.Functions X where
  R := A.scalarSheaf
  ev {U} x := {
    toFun := fun s ↦ (show A.Ring U from s).val x
    map_zero' := rfl
    map_one' := rfl
    map_mul' _ _ := rfl
    map_add' _ _ := rfl }
  res i x s := rfl
  ext {U} {s t} h := Subtype.ext (funext h)
  cont {U} s := by
    let t : A.Ring U := s
    have h : ContinuousOn (extend t) U :=
      fun _ hx ↦ (extend_good t hx).continuousAt.continuousWithinAt
    exact (continuousOn_iff_continuous_domRestrict.mp h).congr (fun x ↦ extend_eq t x)

@[simp] theorem oka_eval (s : A.Ring U) (x : U) : A.oka.ev x s = s.val x := rfl

theorem oka_good (s : Coherence.Coeff A.oka.R U) (hx : x ∈ U) :
    A.Good (extend (A := A) (W := U) s) x := extend_good _ hx

theorem oka_calculus (A : Atlas X) : A.oka.Calculus := by
  intro I fi t W g hg
  let f (x : X) := A.oka.tuple t x
  have hf (x : X) : A.Good f x := by
    apply AnalyticAt.pi
    intro i
    exact (oka_good (A := A) (t i) (show x ∈ (⊤ : Opens X) from trivial)).congr
      (Eventually.of_forall fun z ↦ extend_eq (A := A) (W := ⊤) (t i) ⟨z,trivial⟩)
  refine ⟨A.ofGood W (g ∘ f) (fun x hx ↦ ?_),fun _ ↦ rfl⟩
  exact (hg x hx).comp_of_eq (hf x) (congrArg f ((A.chart x).e.left_inv (A.mem x)))

end Atlas

end ANNS.ChapterIII.ComplexGeometry
