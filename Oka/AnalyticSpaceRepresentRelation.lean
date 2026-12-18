module

public import Oka.AnalyticSpaceRepresentSeparation

/-! Two tests in different charts agree when they induce the same family. This relation gives all changes of charts. -/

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

variable {C D E : Chart F} {P : Opens (Points F)}

structure Related (f : T ⟶ C.source) (g : T ⟶ D.source) : Prop where
  eq : F.pull f C.universal = F.pull g D.universal

namespace Related
variable {f : T ⟶ C.source} {g : T ⟶ D.source} {k : T ⟶ E.source}

theorem refl (f : T ⟶ C.source) : Related (C := C) (D := C) f f := ⟨rfl⟩

theorem symm (h : Related f g) : Related g f := ⟨h.eq.symm⟩

theorem trans (h : Related f g) (l : Related g k) : Related f k := ⟨h.eq.trans l.eq⟩

theorem point (h : Related f g) (t : T) : C.base (f.base t) = D.base (g.base t) :=
  (evaluate_pull f C.universal t).symm.trans
    ((congrArg (fun a => evaluate a t) h.eq).trans (evaluate_pull g D.universal t))

theorem comp (h : Related f g) (l : S ⟶ T) : Related (l ≫ f) (l ≫ g) :=
  ⟨by rw [F.comp,h.eq,F.comp]⟩

theorem unique {l : T ⟶ D.source} (h : Related f g) (a : Related f l) : g = l :=
  D.injective (h.eq.symm.trans a.eq)

theorem exists_lift (D : Chart F) (f : T ⟶ C.source)
    (l : ∀ t, C.base (f.base t) ∈ D.image) :
    ∃ g : T ⟶ D.source, Related f g := by
  obtain ⟨g,e,_⟩ := D.represents (F.pull f C.universal) (by
    rw [F.natural]
    intro t
    exact (foot_evaluate C.universal (f.base t)) ▸
      (show foot (evaluate C.universal (f.base t)) ∈ D.domain from l t))
  exact ⟨g,⟨e.symm⟩⟩
end Related

abbrev Chart.area (C : Chart F) (P : Opens (Points F)) := pre C.base P

theorem transition (C : Chart F) (l : P ≤ D.image) :
    ∃ k : OpenPart.space (C.area P) ⟶ D.source,
      Related (C := C) (OpenPart.inclusion (C.area P)) k :=
  Related.exists_lift D _ (fun x => l x.property)
end Problem
end Oka.Grauert.AnalyticSpace
