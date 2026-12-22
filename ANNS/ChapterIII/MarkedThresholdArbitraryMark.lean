module

public import ANNS.ChapterIII.MarkedThresholdResidualInduction

/-! # ANNS III.2.71–72. The arbitrary-mark problem near compact sets reduces to the maximal-order case -/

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

theorem MaximalCase.near (w : MaximalCase δ) (h : Boundary D)
    (hd : ∀ x, localDim R x ≤ δ) (hc : IsCompact K) (hn : 0 < n)
    (a : ∀ x ∈ K, A.atPoint x ≠ ⊥) : Near h A n K := by
  obtain ⟨d,hK⟩ := bounded_near h.manifold A.finite hc a
  let U : Opens R.space := ⟨_,(analytic_closed
    (analytic_locus h.manifold A.finite (d+1))).isOpen_compl⟩
  let j := inclusion R U
  have e : K ⊆ range j.val.base := by rw [OpenLift.incl_range]; exact hK
  have v : MaximalOrder (A.pull j).ideal d :=
    (MaximalOrder.restrict_iff U).mpr subset_rfl
  exact Near.descend j e (w.bounded (h.restrict j) (dim_restrict h hd j)
    (compact_preimage_open j e hc) hn v)

theorem MaximalCase.dense (w : MaximalCase δ) (h : Boundary D)
    (hd : ∀ x, localDim R x ≤ δ) (hc : IsCompact K) (hn : 0 < n)
    (a : Dense A.ideal.supportᶜ) : Near h A n K :=
  w.near h hd hc hn (fun x _ => stalk_ne_bot a (A.ideal.finite_iff.mp A.finite x))

/-- Both sides retain a common labelled terminal boundary. No change
in the allowed dimensions or the quantification over compact sets. -/
theorem maximal_iff (δ : Dimension.Value) :
    MaximalCase δ ↔ ∀ {R : LocRingSpC} {ι : Type} [Fintype ι] {D : ι → Set R.space}
      (h : Boundary D) {A : FiniteIdeal R} {n : ℕ} {K : Set R.space},
      (∀ x, localDim R x ≤ δ) → IsCompact K → 0 < n →
        Dense A.ideal.supportᶜ → Near h A n K := by
  refine ⟨fun w _ _ _ _ h _ _ _ hd hc hn a => w.dense h hd hc hn a,?_⟩
  intro l R ι _ D h A n K hd hc hn a
  exact l h hd hc hn (a.dense h.manifold A.finite)


end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
