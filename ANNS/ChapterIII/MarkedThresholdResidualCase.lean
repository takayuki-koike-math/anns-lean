module

public import ANNS.ChapterIII.MarkedThresholdNearCompose

/-! # ANNS III.2.71–72. Formulating the maximal-order input and finishing one reduction over a fixed base -/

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

/-- Maximal-order resolution, with a common terminal boundary for the old
and the newly created factors. The dimension bound may be infinite. -/
def MaximalCase (δ : Dimension.Value) : Prop :=
  ∀ {R : LocRingSpC} {ι : Type} [Fintype ι] {D : ι → Set R.space}
    (h : Boundary D) {A : FiniteIdeal R} {n : ℕ} {K : Set R.space},
    (∀ x, localDim R x ≤ δ) → IsCompact K → 0 < n →
      MaximalOrder A.ideal n → Near h A n K

def ResidualCase (δ : Dimension.Value) (d : ℕ) : Prop :=
  ∀ {R : LocRingSpC} {ι : Type} [Fintype ι] {D : ι → Set R.space}
    (h : Boundary D) {A B : FiniteIdeal R} {n : ℕ} {K : Set R.space} {u : ι → ℕ},
    (∀ x, localDim R x ≤ δ) → IsCompact K → 0 < n →
      ResidualBound A n B d → A = single h u * B → Near h A n K

theorem ResidualCase.zero (δ : Dimension.Value) : ResidualCase δ 0 := by
  intro R ι _ D h A B n K u _ _ hn z e
  obtain ⟨k,v⟩ := residual_zero z e hn
  exact v.over K

theorem ResidualCase.step (l : ResidualCase δ d) (hd : ∀ x, localDim R x ≤ δ)
    (hc : IsCompact K) (hn : 0 < n) (z : ResidualBound A n A' (d+1))
    (e : A = single h u * A')
    (v : Resolves h (A.mix n A' (d+1)) (n*(d+1)) univ k) :
    Near h A n K := by
  obtain ⟨T,π,r,B,σ,_,F,f,p,t,w,y⟩ := v
  have g : r.Ends (A.mix n A' (d+1)) (n*(d+1)) ∅ :=
    ⟨B,t,eq_empty_iff_forall_notMem.mpr fun _ a => y ⟨_,a,rfl⟩ (mem_univ _)⟩
  obtain ⟨B₁,B₂,b₁,b₂,a⟩ := g.residual h.manifold hn
  subst A
  obtain ⟨v,hv⟩ := w.factor z b₁ b₂
  refine Near.prepend p b₁ w (l f ?_ ((Route.proper p).isCompact_preimage hc) hn a hv)
  intro y
  rw [r.localDim h.manifold y]
  exact hd _


end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
