module

public import ANNS.ChapterIII.MarkedThresholdCompatible

/-! # ANNS III.2.71–72. Passing the residual factorization through a compatible sequence at any pair of marks -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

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
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

open SurfaceDescent Monomial
namespace Threshold
variable {D : ι → Set R.space} {C : Finset ι} {u : ι → ℕ} {i : ι}
    {A : FiniteIdeal R} {E : Faces ι}
variable [Fintype ι]
variable {F : σ → Set T.space} [Fintype σ]
variable {τ : Type} {G : τ → Set S.space} [Fintype τ]
    {h : Boundary D} {f : Boundary F} {g : Boundary G}
variable {K : Set R.space} {B : FiniteIdeal T} {r : Route π k}
variable {j : S ⟶ R} {q : L ⟶ S} {W : Set R.space}
variable {s : Route ρ d} {A' : FiniteIdeal R} {B' : FiniteIdeal T}

theorem indicator (h : Boundary D) (i : ι) :
    (single h (fun j => if j = i then 1 else 0)).ideal = vanishing R (D i) := by
  apply DefiningIdeal.ext_stalk
  intro x
  rw [show (single h _).ideal.atPoint x =
      term D x (fun j => if j = i then 1 else 0) from stalk h _ x]
  unfold term
  rw [Finset.prod_eq_single i]
  · simp only [ite_true,pow_one]
    rfl
  · intro j _ ne
    simp only [ite_eq_right ne,pow_zero]
  · simp

theorem Compatible.blow (h : Boundary D) (f : Boundary F) (b : Stage π Z)
    (a : Preserves π h f) (w : ∃ i, F i = π.val.base ⁻¹' Z) :
    Compatible (.blow b) h f := by
  obtain ⟨i,e⟩ := w
  refine ⟨a,(fun j => if j = i then 1 else 0),FiniteIdeal.ext fun y => ?_⟩
  exact congrArg (fun I : DefiningIdeal T => I.atPoint y)
    (show ((Route.blow b).exceptionalProduct h.manifold).ideal = _ from by
      rw [Route.exceptional_blow,exceptional_reduced b h.manifold,indicator,e])

theorem Compatible.stratum_step (h : Boundary D) (hc : C.Nonempty)
    (b : Stage π (stratum D C)) :
    Compatible (.blow b) h (h.up hc b) :=
  Compatible.blow h _ b (Preserves.stratum_step h hc b) ⟨none,rfl⟩

theorem Compatible.factor (a : Compatible r h f)
    (z : ResidualBound (single h u * A) n A m)
    (w : r.Follow (single h u * A) n B) (v : r.Follow A m B') :
    ∃ t, B = single f t * B' := by
  rcases le_total m n with l|l
  · obtain ⟨M,p,e⟩ := z.split_le h.manifold w v l
    obtain ⟨t,rfl⟩ := a.controlled p
    exact ⟨t,e⟩
  obtain ⟨p,e⟩ := a.preserves u
  obtain ⟨q,c⟩ := a.exceptional
  refine ⟨p+(m-n) • q,?_⟩
  rw [v.factor_lower h.manifold l w,e,c,single_add,single_smul]


end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
