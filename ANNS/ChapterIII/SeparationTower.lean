module

public import ANNS.ChapterIII.SeparationResolve
public import ANNS.ChapterIII.ResolutionPrefixFinite
public import ANNS.ChapterIII.DesingularizationInput

/-! # ANNS III.2.71–72. The full statement on a bounded finite modification, including all open subsets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

variable {c : T ⟶ R} {b : S ⟶ R} {f : S ⟶ T} {d k : ℕ}

theorem stationary_open (t : Tower π W) (a : Prefix.Stationary t) (U : Opens R.space) :
    {k : ℕ | ¬ IsoOver (t.edge k) (preOpen (t.initial k) U)}.Finite := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp a
  exact (Set.finite_Iio m).subset fun k hk => lt_of_not_ge fun h =>
    hk (iso_on (hm k h).2 (fun _ _ => notMem_empty _))

/-- A finite length bound, with the actual modification, its stationary
tower, the full inverse image of the singular locus and the open-set test. -/
def Desingularizes (R : LocRingSpC) (d : ℕ) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ), n ≤ d ∧ IsComplexManifold T ∧
    Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧ Steps π (singular R) n ∧
    Simple T (π.val.base ⁻¹' singular R) ∧
    ∃ t : Tower π (singular R), Prefix.Stationary t ∧ ∀ U : Opens R.space,
      {k : ℕ | ¬ IsoOver (t.edge k) (preOpen (t.initial k) U)}.Finite

theorem of_steps (h : IsComplexSpace R) (hr : Reduced R)
    (k : IsComplexManifold T) (s : Steps π (singular R) n)
    (hn : n ≤ d) (b : Simple T (π.val.base ⁻¹' singular R)) : Desingularizes R d := by
  have a := s.over (SingularLocus.analytic h) (dense_outside h hr)
  obtain ⟨t,ha⟩ := Prefix.of_steps s
  exact ⟨T,π,n,hn,k,a,iso_regular a,s,b,t,ha,stationary_open t ha⟩

theorem Desingularizes.input (a : Desingularizes R d) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ Nonempty (Tower π (singular R)) := by
  obtain ⟨T,π,_,_,k,_,_,_,_,t,_⟩ := a
  exact ⟨T,π,k,⟨t⟩⟩

theorem Desingularizes.mono (a : Desingularizes R d) (hd : d ≤ k) : Desingularizes R k := by
  obtain ⟨T,π,n,hn,t⟩ := a
  exact ⟨T,π,n,hn.trans hd,t⟩

theorem selected_2_72 (h : Boundary D) (A : Finset ι) :
    Desingularizes (unionSpace D A) (A.card.choose 2) := by
  obtain ⟨T,π,n,hl,k,_,s,b⟩ := resolve_simple h A
  exact of_steps (complex h A) (red h A) k s hl b

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
