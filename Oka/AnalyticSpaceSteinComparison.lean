module

public import Oka.AnalyticSpaceSteinChange
public import Oka.AnalyticSpaceSteinCompose
public import Oka.NormalizeFactorProper

/-! The canonical Stein comparison for arbitrary analytic base change is finite and a homeomorphism. Its being an isomorphism is a sheaf-theoretic condition. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace SteinChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable {P P' : AnalyticSpace} {q : X ⟶ P} {d : P ⟶ Y}
variable {r : P' ⟶ P} {b : P' ⟶ Z}
variable (h : IsSteinFactorization f q d) (t : IsPullback r b d k)
variable {T : AnalyticSpace} {p : W ⟶ T} {l : T ⟶ Z}
variable (u : IsSteinFactorization g p l)

def comparison : T ⟶ P' :=
  (u.universal (first sq h t) b (factor sq h t) (finite h t).finite).exists.choose

theorem triangle : p ≫ comparison sq h t u = first sq h t :=
  (u.universal (first sq h t) b (factor sq h t) (finite h t).finite).exists.choose_spec.1

theorem over : comparison sq h t u ≫ b = l :=
  (u.universal (first sq h t) b (factor sq h t) (finite h t).finite).exists.choose_spec.2

theorem comparison_proper : IsProperMap (comparison sq h t u).base :=
  Normalize.proper_left (k := b.base)
    (congrArg (fun x : T ⟶ Z => x.base) (over sq h t u)) u.proper

theorem bijective : Function.Bijective (comparison sq h t u).base := by
  have d (w : W) :
      (comparison sq h t u).base (p.base w) = (first sq h t).base w :=
    base_apply (triangle sq h t u) w
  constructor
  · intro a c e
    obtain ⟨x,rfl⟩ := u.projection.onto a
    obtain ⟨y,rfl⟩ := u.projection.onto c
    apply (u.fibre_eq x y).mpr
    have k : (first sq h t).base ≫ b.base = g.base :=
      congrArg (fun a : W ⟶ Z => a.base) (factor sq h t)
    exact SteinFactor.component_of_same k (connected sq h t)
      ((d x).symm.trans (e.trans (d y)))
  · intro a
    obtain ⟨w,rfl⟩ := onto sq h t a
    exact ⟨p.base w,d w⟩

def homeomorph : T ≃ₜ P' :=
  (Equiv.ofBijective _ (bijective sq h t u)).toHomeomorphOfContinuousClosed
    (comparison sq h t u).base.hom.continuous (comparison_proper sq h t u).isClosedMap

theorem comparison_finite : FiniteOver (comparison sq h t u).base where
  finite _ := (Set.Subsingleton.finite (fun _ e _ r =>
    (bijective sq h t u).injective (e.trans r.symm)))
  closed _ _ := Evaluated.shrink (comparison_proper sq h t u).isClosedMap

theorem iso_iff : IsIso (comparison sq h t u) ↔ SteinProjection (first sq h t) := by
  constructor
  · intro i
    rw [← triangle sq h t u]
    exact u.projection.comp (SteinProjection.of_iso (asIso (comparison sq h t u)))
  intro e
  obtain ⟨v,⟨w,_⟩,_⟩ := u.unique ((iff_projection sq h t).mpr e)
  let _ := u.projection.epi
  have d : comparison sq h t u = v.hom := (cancel_epi p).mp ((triangle sq h t u).trans w.symm)
  rw [d]
  infer_instance

theorem flat_iso (c : ∀ z, BaseChange.FlatAt k z) : IsIso (comparison sq h t u) :=
  (iso_iff sq h t u).mpr (flat sq h t c).projection
end SteinChange
end Oka.Grauert.AnalyticSpace
