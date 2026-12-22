module

public import ANNS.ChapterIII.MarkedThresholdMaximalReduction

/-! # ANNS III.2.71–72. Only finite local dimension bounds are needed, even for spaces of unbounded dimension -/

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

theorem compact_dimension (g : IsComplexManifold R) (hc : IsCompact K) :
    ∃ (n : ℕ) (U : Opens R.space), K ⊆ U ∧ ∀ y, localDim (R.restrict U) y ≤ n := by
  let V (d : ℕ) := interior {x : R.space | localDim R x ≤ d}
  have e : Monotone V := by
    intro n m a
    exact interior_mono fun x hx => le_trans (show localDim R x ≤ n from hx) (by exact_mod_cast a)
  have s : K ⊆ ⋃ d, V d := by
    intro x _
    obtain ⟨d,U,W,hU,t⟩ := g.chart x
    refine mem_iUnion.mpr ⟨d,mem_interior_iff_mem_nhds.mpr ?_⟩
    apply mem_of_superset (U.isOpen.mem_nhds hU)
    exact fun y hy => (Dimension.smooth (R := R) (x := y) (n := d) ⟨U,W,hy,t⟩).le
  obtain ⟨d,hd⟩ := hc.elim_directed_cover V (fun _ => isOpen_interior) s e.directed_le
  let U : Opens R.space := ⟨V d,isOpen_interior⟩
  refine ⟨d,U,hd,fun y => ?_⟩
  rw [← Dimension.open_eq (inclusion R U)]
  exact interior_subset (s := {x : R.space | localDim R x ≤ d}) y.property

theorem MaximalCase.all_dimensions (w : ∀ d : ℕ, MaximalCase d) :
    MaximalCase ⊤ := by
  intro R ι _ D h A n K _ hc hn t
  obtain ⟨d,U,hU,hd⟩ := compact_dimension h.manifold hc
  let j := inclusion R U
  have e : K ⊆ range j.val.base := by rw [OpenLift.incl_range]; exact hU
  apply Near.descend j e
  exact w d _ hd (compact_preimage_open j e hc) hn (t.pull j)

theorem MaximalCase.mono {ε : Dimension.Value} (w : MaximalCase δ) (e : ε ≤ δ) :
    MaximalCase ε :=
  fun h _ _ _ hd hc hn z => w h (fun x => (hd x).trans e) hc hn z


end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
