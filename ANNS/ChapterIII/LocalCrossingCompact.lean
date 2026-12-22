module

public import ANNS.ChapterIII.LocalCrossingCenter

/-! # ANNS III.2.71–72. Local upper bounds on the number of branches and compact singular sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing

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

open Separation
variable {P Q : SetGerm R x} {c : T ⟶ R} {b : S ⟶ R}

open Depth
variable {k d : ℕ} {E : σ → Set R.space}

attribute [local instance] Piece.immersion Piece.fin
variable (a : Piece E)

theorem Charts.upper (g : Charts E) (h : IsComplexSpace R) (x : R.space) :
    ∀ᶠ y in 𝓝 x, Depth.count R y ≤ Depth.count R x := by
  obtain ⟨a,ha,he⟩ := g.center h x
  filter_upwards [a.open_region.mem_nhds ha] with y hy
  exact (a.bound h hy).trans_eq he

theorem Charts.closed (g : Charts E) (h : IsComplexSpace R) (n : ℕ) :
    IsClosed (atLeast R n) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  exact (g.upper h x).mono fun _ he hz => hx (le_trans hz he)

theorem Charts.bound_on (g : Charts E) (h : IsComplexSpace R) {K : Set R.space}
    (hk : IsCompact K) : ∃ n, ∀ x ∈ K, Depth.count R x ≤ n := by
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun a : Piece E => a.region)
    (fun a => a.open_region) (fun x _ => mem_iUnion.mpr (g x))
  refine ⟨s.sup (fun a => a.parts.card),?_⟩
  intro x hx
  obtain ⟨a,ha,he⟩ := mem_iUnion₂.mp (hs hx)
  exact (a.bound h he).trans (Finset.le_sup (f := fun a : Piece E => a.parts.card) ha)

theorem Charts.bounded (g : Charts E) (h : IsComplexSpace R)
    (hc : IsCompact (singular R)) : ∃ n, Bounded R (n+1) := by
  obtain ⟨n,hn⟩ := g.bound_on h hc
  refine ⟨n,fun x => ?_⟩
  by_cases he : x ∈ singular R
  · exact (hn x he).trans (Nat.le_succ _)
  rw [← g.two h] at he
  change ¬ 2 ≤ Depth.count R x at he
  omega

theorem Bounded.empty (b : Bounded R n) (hn : n < k) : atLeast R k = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun x hx => hn.not_ge (le_trans hx (b x))

theorem Bounded.mono (b : Bounded R n) (hn : n ≤ k) : Bounded R k :=
  fun x => (b x).trans hn

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
