module

public import Oka.AnalyticSpaceDescent

/-! Local complex algebra maps to a one-point analytic space are induced by unique morphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize AnalyticGerm


namespace Infinitesimal
variable {W X Y Z : AnalyticSpace}

variable {D : AnalyticSpace} {t : D} {x : X}

theorem preserves_residue (φ : X.LocalRing x →+* D.LocalRing t)
    (k : IsLocalHom φ) (e : ∀ z, φ (X.scalarAt x z) = D.scalarAt t z) (s : X.LocalRing x) :
    D.residue t (φ s) = X.residue x s := by
  have h : s - X.scalarAt x (X.residue x s) ∈ IsLocalRing.maximalIdeal (X.LocalRing x) := by
    rw [maximal_iff,map_sub,residue_scalar,sub_self]
  have l : IsLocalRing.maximalIdeal (X.LocalRing x) ≤
      Ideal.comap φ (IsLocalRing.maximalIdeal (D.LocalRing t)) :=
    ((IsLocalRing.local_hom_tfae φ).out 1 4).mp k
  have a := (maximal_iff t _).mp (l h)
  rwa [map_sub,e,map_sub,residue_scalar,sub_eq_zero] at a

variable [Subsingleton D]

theorem realizable {f : TopCat.of D ⟶ TopCat.of X}
    (φ : ∀ p : D, X.LocalRing (f p) →+* D.LocalRing p) :
    GermFamily.Realizable (R := D.R) (S := X.R) (f := f) φ := by
  intro U s p
  obtain ⟨V,i,h,a,l⟩ := StalkRing.repr
    (φ p.val (germ X.R (show f p.val ∈ U from p.property) s)) p.property
  refine ⟨V,i,h,a,fun q => ?_⟩
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  have e : q = p := Subsingleton.elim _ _
  subst q
  exact l

theorem of_local (φ : X.LocalRing x →+* D.LocalRing t)
    (k : IsLocalHom φ) (e : ∀ z, φ (X.scalarAt x z) = D.scalarAt t z) :
    ∃ f : D ⟶ X, ∃ a : f.base t = x, f.atPoint t a = φ := by
  let i := constArrow D x
  let ψ : ∀ p : D, X.LocalRing (i p) →+* D.LocalRing p :=
    fun p => (Subsingleton.elim t p) ▸ φ
  have d : MorphismData i ψ := by
    refine ⟨realizable (D := D) (X := X) ψ,?_,?_⟩
    · intro p
      have a : p = t := Subsingleton.elim _ _
      subst p
      exact preserves_residue φ k e
    intro p
    have a : p = t := Subsingleton.elim _ _
    subst p
    exact e
  exact ⟨d.morphism,rfl,d.stalkMap t⟩

theorem hom_ext {f g : D ⟶ X} (a : f.base t = x) (b : g.base t = x)
    (e : f.atPoint t a = g.atPoint t b) : f = g := by
  have l (p : D) : f.base p = x := (congrArg f.base (Subsingleton.elim p t)).trans a
  have r (p : D) : g.base p = x := (congrArg g.base (Subsingleton.elim p t)).trans b
  apply ext_common (fun _ => x) l r
  intro p
  have h : p = t := Subsingleton.elim _ _
  subst p
  exact e
end Infinitesimal
end Oka.Grauert.AnalyticSpace
