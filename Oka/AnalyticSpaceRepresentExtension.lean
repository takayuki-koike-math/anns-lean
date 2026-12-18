module

public import Oka.AnalyticSpaceRepresentPieces

/-! Every section in a chart extends uniquely to the glued sheaf over opens contained in the image of that chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace Problem.Cover
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {F : Problem Y}
variable {c : Cover F} {P Q : Opens (Points F)} {i j : Y}

theorem extend (l : P ≤ (c.chart i).image)
    (a : Coeff (c.chart i).source.R ((c.chart i).area P)) :
    ∃ b : Pieces c P, Match b ∧ b i = a := by
  choose b w using fun j : Y => transport (c.chart j) l a
  refine ⟨b,?_,?_⟩
  · intro j k T f g h t u v
    let U := pre f.base ((c.chart j).area P)
    let m := OpenPart.inclusion U
    let x : U := ⟨t,u⟩
    obtain ⟨r,a'⟩ := Related.exists_lift (c.chart i) (m ≫ f) (fun y => l y.property)
    have hx : r.base x ∈ (c.chart i).area P := by
      change (c.chart i).base (r.base x) ∈ P
      rw [← a'.point]
      exact u
    apply ((OpenPart.immersion U).stalk x).injective
    exact (comp_stalk m f x _).symm.trans
      ((w j (m ≫ f) r a' x u hx).trans
        ((w k (m ≫ g) r ((h.comp m).symm.trans a') x v hx).symm.trans
          (comp_stalk m g x _)))
  apply GermFamily.germ_ext
  intro x
  let id := 𝟙 (c.chart i).source
  have h := w i id id (Related.refl id) x.val x.property x.property
  exact (identity_at x.val _).symm.trans (h.trans (identity_at x.val _))

theorem view_bijective (l : P ≤ (c.chart i).image) : Function.Bijective (view c i P) := by
  refine ⟨view_injective l,fun a => ?_⟩
  obtain ⟨b,h,rfl⟩ := extend l a
  exact ⟨assemble h,assemble_view h i⟩

def viewEquiv (l : P ≤ (c.chart i).image) :
    Coeff (sheaf c) P ≃+* Coeff (c.chart i).source.R ((c.chart i).area P) :=
  RingEquiv.ofBijective (view c i P) (view_bijective l)
end Problem.Cover
end Oka.Grauert.AnalyticSpace
