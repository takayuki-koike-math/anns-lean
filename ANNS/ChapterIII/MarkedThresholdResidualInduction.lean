module

public import ANNS.ChapterIII.MarkedThresholdResidualCase

/-! # ANNS III.2.71–72. Induction on the residual order on successively smaller neighbourhoods of a compact set -/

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

omit [Fintype ι] in
theorem dim_restrict (h : Boundary D) (hd : ∀ x, localDim R x ≤ δ)
    (j : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val] (y : S.space) :
    localDim S y ≤ δ := by
  rw [(Route.chart j).localDim h.manifold y]
  exact hd _

theorem ResidualCase.succ (l : ResidualCase δ d) (w : MaximalCase δ) :
    ResidualCase δ (d+1) := by
  intro R ι _ D h A B n K u hd hc hn z e
  have hs : 0 < n*(d+1) := Nat.mul_pos hn (Nat.succ_pos _)
  obtain ⟨U,k,hU,p⟩ := w h hd hc hs (z.maximal h.manifold hn (Nat.succ_pos _))
  let j := inclusion R U
  have he : K ⊆ range j.val.base := by rw [OpenLift.incl_range]; exact hU
  rw [FiniteIdeal.pull_mix] at p
  apply Near.descend j he
  refine l.step (u := u) (h := h.restrict j) (dim_restrict h hd j)
    (compact_preimage_open _ he hc) hn (z.pull j) ?_ p
  rw [e,FiniteIdeal.pull_mul,restricted]

theorem MaximalCase.residual (w : MaximalCase δ) (d : ℕ) : ResidualCase δ d := by
  induction d with
  | zero => exact ResidualCase.zero _
  | succ d l => exact l.succ w

theorem MaximalCase.bounded (w : MaximalCase δ) (h : Boundary D)
    (hd : ∀ x, localDim R x ≤ δ) (hc : IsCompact K) (hn : 0 < n)
    (v : MaximalOrder A.ideal d) : Near h A n K :=
  w.residual d h hd hc hn (ResidualBound.start v A n)
    (show A = single h 0 * A by rw [single_zero,one_mul])

end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
