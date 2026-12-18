module

public import Oka.AnalyticSpaceBaseFibre
public import Oka.AnalyticSpaceTestPair

/-! The categorical pullback lifts compatible local maps into arbitrary local Artin test rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)

variable {C : Type} [CommRing C] [IsLocalRing C] [IsArtinianRing C]

include sq in
theorem lifts (w : W) (a : f.base (j.base w) = k.base (g.base w))
    (α : X.LocalRing (j.base w) →+* C) (β : Z.LocalRing (g.base w) →+* C)
    (l : IsLocalHom α) (r : IsLocalHom β)
    (e : ∀ s, α (f.atPoint (j.base w) a s) = β (k.stalkMap (g.base w) s)) :
    ∃ γ : W.LocalRing w →+* C, (∀ s, γ (j.stalkMap w s) = α s) ∧
      ∀ s, γ (g.stalkMap w s) = β s := by
  have c (z : ℂ) : α (X.scalarAt (j.base w) z) = β (Z.scalarAt (g.base w) z) := by
    have q := e (Y.scalarAt _ z)
    rw [at_scalar] at q
    exact q.trans (congrArg β (k.scalar _ z))
  obtain ⟨D,d,t,v,hv,⟨i,b,u⟩,⟨m,p,o⟩⟩ := Infinitesimal.pair α β l r c
  have h : i ≫ f = m ≫ k := by
    have A : (i ≫ f).base t = k.base (g.base w) := (congrArg f.base b).trans a
    have B : (m ≫ k).base t = k.base (g.base w) := congrArg k.base p
    apply Infinitesimal.hom_ext A B
    apply RingHom.ext
    intro s
    apply hv
    exact (congrArg v (at_comp i f t b a A s)).trans ((u _).trans ((e s).trans
      ((o _).symm.trans (congrArg v (at_comp m k t p rfl B s)).symm)))
  let σ := sq.lift _ _ h
  have h₁ : σ ≫ j = i := sq.lift_fst _ _ h
  have h₂ : σ ≫ g = m := sq.lift_snd _ _ h
  have q : σ.base t = w := (embedding sq).injective
    (Prod.ext ((base_apply h₁ t).trans b) ((base_apply h₂ t).trans p))
  refine ⟨v.comp (σ.atPoint t q),fun s => ?_,fun s => ?_⟩
  · have y : (σ ≫ j).base t = j.base w := (base_apply h₁ t).trans b
    exact (congrArg v ((at_comp σ j t q rfl y s).symm.trans
      (DFunLike.congr_fun (at_equal h₁ t y b) s))).trans (u _)
  have y : (σ ≫ g).base t = g.base w := (base_apply h₂ t).trans p
  exact (congrArg v ((at_comp σ g t q rfl y s).symm.trans
    (DFunLike.congr_fun (at_equal h₂ t y p) s))).trans (o _)
end BaseChange
end Oka.Grauert.AnalyticSpace
