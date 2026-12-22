module

public import ANNSUedaBridge.OrderDivision

/-! # ANNS IV.8.3. The comparison morphism for the conormal tensor power. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
namespace System
variable {J : Type} {Ω : Set X} {m n : ℕ} (A : System C J Ω)
namespace Power

def index (p : C) : {i // p ∈ A.W i} :=
  ⟨(mem_iUnion.mp (A.covers p.property)).choose,(mem_iUnion.mp (A.covers p.property)).choose_spec⟩

def toLayer (n : ℕ) (p : C) : Fiber A p →+ R p (n+1) :=
  (mult A p (index A p).val (index A p).property n).comp (Pi.evalAddMonoidHom _ (index A p))

variable [T2Space X] (h : interior C = ∅) (ha : A.Order 1)

include h ha

theorem toLayer_at (p : C) (f : Fiber A p) (hf : Matches A n p f) (i : J) (hi : p ∈ A.W i) :
    toLayer A n p f = mult A p i hi n (f ⟨i,hi⟩) := by
  change mult A p (index A p).val (index A p).property n (f (index A p)) = _
  rw [hf _ _ (index A p).property hi]
  exact (mult_change A _ _ _ h ha i hi n _).symm

theorem toLayer_section (n : ℕ) {V : Opens C} {b : (p : V) → Fiber A p.val}
    (hb : (conormalPower A n).pred b) :
    (degree C n).pred (U := V) (fun p => toLayer A n p.val (b p)) := by
  refine (degree_test _).mpr ⟨?_,fun _ => mult_lower _ _ _ _ _ _⟩
  apply TopCat.LocalPredicate.locality
  intro p
  let i := (index A p.val).val
  let D := V ⊓ A.W i
  let a : S D 0 := ⟨fun q => b ⟨q.val,q.property.1⟩ ⟨i,q.property.2⟩,hb.2 i⟩
  refine ⟨D,⟨p.property,(index A p.val).property⟩,homOfLE inf_le_left,?_⟩
  have e : (fun q : D => toLayer A n q.val (b ⟨q.val,q.property.1⟩)) =
      fun q : D => mult A q.val i q.property.2 n (a.val q) := by
    funext q
    exact toLayer_at A h ha _ _ (hb.1 ⟨q.val,q.property.1⟩) i q.property.2
  exact e.symm ▸ local_product A i inf_le_right a n

end Power
end System

end
end ANNS.ChapterIV.SmoothCurve
