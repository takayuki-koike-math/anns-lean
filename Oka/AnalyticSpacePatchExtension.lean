module

public import Oka.AnalyticSpacePatchPieces

/-! Any section on a single chart over an open of the product extends uniquely to all overlapping charts. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian


namespace ProductPatch
variable {W X Y Z : AnalyticSpace}
variable {C D E : ProductPatch X Z} {P Q : Opens (X × Z)}
variable {i j : X × Z}

theorem extend (l : P ≤ (chart i).domain)
    (a : Coeff (chart i).source.R ((chart i).region P)) :
    ∃ b : Pieces P, Match b ∧ b i = a := by
  choose b w using fun j : X × Z => transport (chart j) l a
  refine ⟨b,?_,?_⟩
  · intro j k T f g h t u v
    let U := pre f.base ((chart j).region P)
    let m := OpenPart.inclusion U
    let x : U := ⟨t,u⟩
    obtain ⟨r,d,e⟩ := (chart i).exists_lift ((m ≫ f) ≫ (chart j).fst)
      ((m ≫ f) ≫ (chart j).snd) (fun y => l y.property)
    have c : Related (m ≫ f) r := ⟨d.symm,e.symm⟩
    have hx : r.base x ∈ (chart i).region P := by
      change (chart i).base (r.base x) ∈ P
      rw [← c.point]
      exact u
    apply ((OpenPart.immersion U).stalk x).injective
    exact (comp_stalk m f x _).symm.trans
      ((w j (m ≫ f) r c x u hx).trans
        ((w k (m ≫ g) r ((h.comp m).symm.trans c) x v hx).symm.trans
          (comp_stalk m g x _)))
  apply GermFamily.germ_ext
  intro x
  let id := 𝟙 (chart i).source
  have h := w i id id (Related.refl id) x.val x.property x.property
  exact (identity_at x.val _).symm.trans (h.trans (identity_at x.val _))

theorem view_bijective (l : P ≤ (chart i).domain) : Function.Bijective (view i P) := by
  refine ⟨view_injective l,fun a => ?_⟩
  obtain ⟨b,h,rfl⟩ := extend l a
  exact ⟨assemble h,assemble_view h i⟩

def viewEquiv (l : P ≤ (chart i).domain) :
    Coeff (sheaf X Z) P ≃+* Coeff (chart i).source.R ((chart i).region P) :=
  RingEquiv.ofBijective (view i P) (view_bijective l)
end ProductPatch
end Oka.Grauert.AnalyticSpace
