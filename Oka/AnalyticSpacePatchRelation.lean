module

public import Oka.AnalyticSpacePatchBasic

/-! Compatibility of two test morphisms into product charts, and change of charts over a smaller open. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian OpenPart


namespace ProductPatch
variable {W X Y Z : AnalyticSpace}
variable {C D E : ProductPatch X Z} {P Q : Opens (X × Z)}

variable {T S : AnalyticSpace}
structure Related (f : T ⟶ C.source) (g : T ⟶ D.source) : Prop where
  left : f ≫ C.fst = g ≫ D.fst
  right : f ≫ C.snd = g ≫ D.snd

namespace Related
variable {f : T ⟶ C.source} {g : T ⟶ D.source} {k : T ⟶ E.source}

theorem refl (f : T ⟶ C.source) : Related (C := C) (D := C) f f := ⟨rfl,rfl⟩

theorem symm (h : Related f g) : Related g f := ⟨h.left.symm,h.right.symm⟩

theorem trans (h : Related f g) (l : Related g k) : Related f k :=
  ⟨h.left.trans l.left,h.right.trans l.right⟩

theorem point (h : Related f g) (t : T) : C.base (f.base t) = D.base (g.base t) :=
  Prod.ext (base_apply h.left t) (base_apply h.right t)

theorem comp (h : Related f g) (l : S ⟶ T) : Related (l ≫ f) (l ≫ g) := by
  constructor
  · rw [Category.assoc,h.left,Category.assoc]
  rw [Category.assoc,h.right,Category.assoc]

theorem unique {l : T ⟶ D.source} (h : Related f g) (a : Related f l) : g = l :=
  D.hom_ext (h.left.symm.trans a.left) (h.right.symm.trans a.right)
end Related

abbrev region (C : ProductPatch X Z) (P : Opens (X × Z)) := pre C.base P

theorem transition (C : ProductPatch X Z) (l : P ≤ D.domain) :
    ∃ k : space (C.region P) ⟶ D.source,
      Related (C := C) (inclusion (C.region P)) k := by
  let i := inclusion (C.region P)
  obtain ⟨k,h,w⟩ := D.exists_lift (i ≫ C.fst) (i ≫ C.snd) (fun x => l x.property)
  exact ⟨k,h.symm,w.symm⟩
end ProductPatch
end Oka.Grauert.AnalyticSpace
