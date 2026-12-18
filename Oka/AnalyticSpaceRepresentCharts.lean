module

public import Oka.AnalyticSpaceRepresentProblem

/-! Universal elements identify local models with open pieces of the set of points. All test maps, including those from nonreduced sources, lift uniquely over the specified open. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace Problem
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {F : Problem Y}

namespace Chart
variable (C : Chart F)

def point (x : C.source) : F.Obj pt := evaluate C.universal x

theorem over (x : C.source) : foot (C.point x) ∈ C.domain :=
  foot_evaluate _ x ▸ C.inside x

theorem injective {f g : T ⟶ C.source}
    (e : F.pull f C.universal = F.pull g C.universal) : f = g := by
  have a : ∀ t, (F.proj (F.pull g C.universal)).base t ∈ C.domain := by
    rw [F.natural]
    exact fun t => C.inside (g.base t)
  exact (C.represents _ a).unique e rfl

theorem point_injective : Function.Injective C.point := by
  intro x y e
  exact base_apply (C.injective (f := pointIn x) (g := pointIn y) e) star

theorem range_iff (p : F.Obj pt) : p ∈ range C.point ↔ foot p ∈ C.domain := by
  constructor
  · rintro ⟨x,rfl⟩
    exact C.over x
  intro t
  obtain ⟨f,e,_⟩ := C.represents p (fun z => (Subsingleton.elim star z) ▸ t)
  exact ⟨f.base star,(evaluate_pull f C.universal star).symm.trans
    ((congrArg (fun s => evaluate s star) e).trans (evaluate_point _))⟩

abbrev region (a : F.Obj T) := pre (F.proj a).base C.domain

theorem lifts (a : F.Obj T) :
    ∃! f : OpenPart.space (C.region a) ⟶ C.source,
      F.pull f C.universal = F.pull (OpenPart.inclusion (C.region a)) a :=
  C.represents _ (by rw [F.natural]; exact fun z => z.property)

theorem local_points (a : F.Obj T) :
    ∃ f : OpenPart.space (C.region a) ⟶ C.source, ∀ x, C.point (f.base x) = evaluate a x.val := by
  obtain ⟨f,e,_⟩ := C.lifts a
  exact ⟨f,fun x => (evaluate_pull f C.universal x).symm.trans
    ((congrArg (fun b => evaluate b x) e).trans (evaluate_pull _ a x))⟩
end Chart

theorem Descent.ext (h : F.Descent) {I : Type} {C : I → AnalyticSpace} (u : ∀ i, C i ⟶ T)
    (l : ∀ i, OpenImmersion (u i)) (c : ∀ t : T, ∃ i, t ∈ Set.range (u i).base)
    {a b : F.Obj T} (e : ∀ i, F.pull (u i) a = F.pull (u i) b) : a = b :=
  (h u l c (fun i => F.pull (u i) b) (by
    intro i j W f g k
    rw [← F.comp,← F.comp,k])).unique e (fun _ => rfl)

def Model.equivalence (M : Model F) (T : AnalyticSpace) : (T ⟶ M.source) ≃ F.Obj T :=
  Equiv.ofBijective (fun f => F.pull f M.universal)
    ⟨fun _ _ h => (M.represents _).unique h rfl,fun a => (M.represents a).exists⟩
end Problem
end Oka.Grauert.AnalyticSpace
