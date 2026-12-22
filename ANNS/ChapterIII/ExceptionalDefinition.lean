module

public import ANNS.ChapterIII.ExceptionalMinimum

/-! # ANNS III.2.186. Grauert's exceptional analytic sets with the natural morphism of sheaves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1470000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Contraction SteinFactorization
variable {f : R ⟶ T} {A B Z : Set R.space} {U V : Opens R.space}
variable (h : IsComplexSpace R)

/-- Literal contraction data on X, not just on a neighbourhood of A.
    The isomorphism of the two complements is required to be over f. -/
structure Contracts (f : R ⟶ T) (A : Set R.space) : Prop where
  complex : IsComplexSpace T
  proper : IsProperMap f.val.base
  onto : Function.Surjective f.val.base
  finite : (f.val.base '' A).Finite
  saturated : f.val.base ⁻¹' (f.val.base '' A) = A
  outside : ∃ (V : Opens R.space) (U : Opens T.space),
    (V : Set R.space) = Aᶜ ∧ (U : Set T.space) = (f.val.base '' A)ᶜ ∧
    ∃ e : R.restrict V ≅ T.restrict U,
      e.hom ≫ LocRingSpC.inclusion T U = LocRingSpC.inclusion R V ≫ f
  structure_iso : IsIso (structureMap f)

/-- III.2.186 with the hypotheses on the manifold and on A included. -/
def IsExceptional (R : LocRingSpC) (A : Set R.space) : Prop :=
  IsComplexManifold R ∧ Candidate R A ∧ ∃ (T : LocRingSpC) (f : R ⟶ T), Contracts f A

namespace Contracts
variable (p : Contracts f A)
include p

theorem projection :
    Oka.Grauert.AnalyticSpace.SteinProjection (OkaSpace.holomorphic h p.complex f) :=
  ⟨p.proper,(Oka.Grauert.Evaluated.iso_iff _).mpr
    ((iso_iff_bijective f).mp p.structure_iso)⟩

theorem off (y : T.space) (hy : y ∉ f.val.base '' A) :
    (f.val.base ⁻¹' {y}).Subsingleton := by
  obtain ⟨V,U,i,_,e,b⟩ := p.outside
  have a (x : R.space) (hx : f.val.base x = y) : x ∈ V :=
    (show x ∈ (V : Set R.space) by rw [i]; exact fun t => hy ⟨x,t,hx⟩)
  have w (x : V) : ((underlyingHomeo e) x).val = f.val.base x.val :=
    congrArg (fun g : R.restrict V ⟶ T => g.val.base x) b
  intro x hx z hz
  let l : V := ⟨x,a x hx⟩
  let r : V := ⟨z,a z hz⟩
  have j : underlyingHomeo e l = underlyingHomeo e r := Subtype.ext
    ((w l).trans ((show f.val.base x = y from hx).trans
      ((show f.val.base z = y from hz).symm.trans (w r).symm)))
  exact congrArg Subtype.val ((underlyingHomeo e).injective j)

include h in
theorem component (hx : x ∈ A) : connectedComponentIn A x = f.val.base ⁻¹' {f.val.base x} := by
  let := p.complex.hausdorff
  let C := connectedComponentIn A x
  have c : _root_.IsPreconnected (f.val.base '' C) :=
    isPreconnected_connectedComponentIn.image _ p.proper.continuous.continuousOn
  have i : f.val.base '' C ⊆ f.val.base '' A := image_mono (connectedComponentIn_subset _ _)
  have w := isolated_in_connected (D := T.space) c p.finite
    (mem_image_of_mem _ (mem_connectedComponentIn hx)) (.of_forall fun _ hz => i hz)
  refine Subset.antisymm (image_subset_iff.mp w) ?_
  apply ((p.projection h).connected (f.val.base x)).2.subset_connectedComponentIn rfl
  exact (preimage_mono (singleton_subset_iff.mpr (mem_image_of_mem _ hx))).trans p.saturated.le

theorem singleton (i : IsConnected A) : ∃ y : T.space, f.val.base '' A = {y} := by
  let := p.complex.hausdorff
  obtain ⟨x,hx⟩ := i.1
  have c := i.2.image _ p.proper.continuous.continuousOn
  have t : f.val.base x ∈ f.val.base '' A := mem_image_of_mem _ hx
  exact ⟨_,Subset.antisymm
    (isolated_in_connected (D := T.space) c p.finite t (.of_forall fun _ e => e))
    (singleton_subset_iff.mpr t)⟩
end Contracts

/-- A proper projection with finite fibres off the exceptional values
    automatically has the required biholomorphic restriction. -/
theorem of_projection (k : IsComplexSpace T)
    (t : Oka.Grauert.AnalyticSpace.SteinProjection (OkaSpace.holomorphic h k f))
    (d : (f.val.base '' A).Finite) (e : f.val.base ⁻¹' (f.val.base '' A) = A)
    (b : ∀ y ∉ f.val.base '' A, (f.val.base ⁻¹' {y}).Finite) : Contracts f A := by
  let := k.hausdorff
  let U : Opens T.space := ⟨((f.val.base '' A : Set T.space))ᶜ,(show (f.val.base '' A : Set T.space).Finite from d).isClosed.isOpen_compl⟩
  let V : Opens R.space := (Opens.map f.val.base).obj U
  have a : (V : Set R.space) = Aᶜ :=
    congrArg (fun W : Set R.space => Wᶜ) e
  let w : ∀ x, x ∈ V ↔ f.val.base x ∈ U := fun _ => Iff.rfl
  have := onOpens_iso (OkaSpace.holomorphic h k f) V U w t b
  exact ⟨k,t.proper,t.onto,d,e,
    ⟨V,U,a,rfl,OkaSpace.functor.mapIso (asIso (onOpens (OkaSpace.holomorphic h k f) V U w)),
      restrictTo_comp h k f V U w⟩,(iso_iff_bijective _).mpr t.sections⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional

