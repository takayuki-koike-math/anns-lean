module

public import Oka.AnalyticSpaceValues
public import Oka.EvaluatedConnected

/-! A proper morphism inducing a direct-image isomorphism has connected fibres and admits descent of all holomorphic morphisms constant on its fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}
variable {q : X ⟶ W} {k : W ⟶ Y} {f : X ⟶ Y}

/-- The structure-sheaf isomorphism refers to the specified morphism, including on nilpotents. -/
structure SteinProjection (q : X ⟶ W) : Prop where
  proper : IsProperMap q.base
  structure_iso : IsIso q.lift.σ

namespace SteinProjection
variable (h : SteinProjection q)
include h

theorem sections (V : Opens W) : Function.Bijective (pull q.lift.σ V) :=
  (Evaluated.iso_iff q.lift.σ).mp h.structure_iso V

theorem onto : Function.Surjective q.base :=
  Evaluated.onto W.evaluations h.proper.isClosedMap h.structure_iso

theorem connected (w : W) : IsConnected (Fiber q.base w) :=
  Evaluated.connected q.values h.proper.isClosedMap h.structure_iso w

theorem quotient : Topology.IsQuotientMap q.base :=
  h.proper.isClosedMap.isQuotientMap q.base.hom.continuous h.onto

theorem epi : Epi q := epi_of_injective q h.onto fun V => (h.sections V).injective

theorem lift_over (f : X ⟶ Y) (m : TopCat.of W ⟶ TopCat.of Y) (e : q.base ≫ m = f.base) :
    ∃! l : W ⟶ Y, l.base = m ∧ q ≫ l = f := by
  obtain ⟨σ,v,c,t⟩ := f.reindex _ e
  have d : Evaluated.Lifts q.lift.σ (j := m) σ :=
    Evaluated.lifts_of_iso (k := m) h.structure_iso σ
  have a := d.descends h.onto q.values v
  have b (z : ℂ) : pull d.arrow ⊤ (Y.scalars z) = W.scalars z :=
    (h.sections ⊤).injective ((d.equation ⊤ _).trans ((c z).trans (q.constants z).symm))
  let l : W ⟶ Y := ofValues m d.arrow a b
  have r : q ≫ l = f := by
    apply Hom.section_ext (fun x => congrArg (fun u : TopCat.of X ⟶ TopCat.of Y => u x) e)
    intro U i s
    exact (d.equation U s).trans (t U i s)
  let _ := h.epi
  exact ⟨l,⟨rfl,r⟩,fun j hj => (cancel_epi q).mp (hj.2.trans r.symm)⟩

theorem descend (f : X ⟶ Y) (c : ∀ x y, q.base x = q.base y → f.base x = f.base y) :
    ∃! l : W ⟶ Y, q ≫ l = f := by
  choose s hs using h.onto
  let g : W → Y := fun w => f.base (s w)
  have a : g ∘ q.base = f.base := funext fun _ => c _ _ (hs _)
  have b : Continuous g := h.quotient.continuous_iff.mpr (by
    rw [a]; exact f.base.hom.continuous)
  let m : TopCat.of W ⟶ TopCat.of Y := TopCat.ofHom ⟨g,b⟩
  obtain ⟨l,⟨_,r⟩,_⟩ := h.lift_over f m (by ext1 x; exact congrFun a x)
  let _ := h.epi
  exact ⟨l,r,fun j hj => (cancel_epi q).mp (hj.trans r.symm)⟩
end SteinProjection
end Oka.Grauert.AnalyticSpace
