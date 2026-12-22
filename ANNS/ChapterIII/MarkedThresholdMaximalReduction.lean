module

public import ANNS.ChapterIII.MarkedThresholdArbitraryMark

/-! # ANNS III.2.71–72. Reducing III.2.71 including formula (168) to compatible maximal-order resolution -/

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
open OpenRestriction
open Dimension
variable {δ : Dimension.Value}
open Components
variable {K₀ : Set R.space}

def noDivisors (R : LocRingSpC) : Empty → Set R.space := Empty.elim

theorem vacant (g : IsComplexManifold R) : Boundary (noDivisors R) := by
  refine ⟨g,fun i => i.elim,?_⟩
  intro x
  obtain ⟨m,U,V,hx,⟨e⟩⟩ := g.chart x
  let j := inclusion R U
  let _ : LocallyRingedSpace.IsOpenImmersion e.inv.val := iso_open e.symm
  let _ := comp_open e.inv j
  let p : (R.restrict U).space := ⟨x,hx⟩
  let s : through (noDivisors R) x ↪ Fin m := ⟨fun a => a.val.elim,fun a => a.val.elim⟩
  exact axes_of_local (fun i => i.elim) (e.inv ≫ j) (e.hom.val.base p)
    (congrArg j.val.base (congrArg (fun b : R.restrict U ⟶ R.restrict U => b.val.base p)
      e.hom_inv_id)) s (fun i => i.val.elim)

theorem MaximalCase.log (w : MaximalCase δ) (g : IsComplexManifold R)
    (hd : ∀ x, localDim R x ≤ δ) (hc : IsCompact K)
    (a : LocallyFinitelyGenerated I.asModule) (z : Dense I.supportᶜ) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U), LogResolution (Resolution.restrict I U) π :=
  (w.dense (A := ⟨I,a⟩) (vacant g) hd hc (Nat.succ_pos 0) z).log z

theorem MaximalCase.theorem_2_71 (w : MaximalCase δ) (g : IsComplexManifold R)
    (hd : ∀ x, localDim R x ≤ δ) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) := by
  obtain ⟨U,hU,T,π,a⟩ := w.log g hd hc hi.1 (hn.dense g hi.1)
  exact ⟨U,hU,T,π,a,a.formula_168⟩


end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
