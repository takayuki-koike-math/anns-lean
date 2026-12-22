module

public import ANNS.ChapterIII.LocalCrossingRestriction

/-! # ANNS III.2.71–72. Resolving near arbitrary bounded subsets and on connected normal-crossing spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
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

open Dimension
open scoped ENat

theorem NC.near (g : NC R) (h : IsComplexSpace R) (hr : Reduced R)
    (K : Set R.space) (b : ∀ x ∈ K, Depth.count R x ≤ n+1) :
    ∃ V : Opens R.space, K ⊆ V ∧ Desingularizes (R.restrict V) n := by
  let V : Opens R.space := ⟨(atLeast R (n+2))ᶜ,(Charts.closed g h _).isOpen_compl⟩
  have hs : K ⊆ V := fun x hx => (Nat.lt_succ_of_le (b x hx)).not_ge
  let i := inclusion R V
  refine ⟨V,hs,(g.restrict i).bound (space_out i h) (ReducedFunctions.reduced_open i hr) ?_⟩
  intro y
  rw [← count_open i h (space_out i h)]
  exact le_of_not_gt (show ¬ n+2 ≤ Depth.count R (i.val.base y) from (show V from y).property)

theorem NC.near_compact (g : NC R) (h : IsComplexSpace R) (hr : Reduced R)
    {K : Set R.space} (hc : IsCompact K) :
    ∃ (V : Opens R.space) (n : ℕ), K ⊆ V ∧ Desingularizes (R.restrict V) n := by
  obtain ⟨n,hn⟩ := Charts.bound_on g h hc
  obtain ⟨V,hV,t⟩ := g.near h hr K (fun x hx => (hn x hx).trans (Nat.le_succ _))
  exact ⟨V,n,hV,t⟩

theorem NC.near_point (g : NC R) (h : IsComplexSpace R) (hr : Reduced R) (x : R.space) :
    ∃ V : Opens R.space, x ∈ V ∧ Desingularizes (R.restrict V) (Depth.count R x - 1) := by
  obtain ⟨V,hV,hg⟩ := g.near (n := Depth.count R x - 1) h hr {x} (by
    rintro y rfl
    omega)
  exact ⟨V,hV (mem_singleton _),hg⟩

theorem NC.connected_bound [PreconnectedSpace R.space] (g : NC R)
    (h : IsComplexSpace R) (hr : Reduced R) (x : R.space) :
    Desingularizes R (ambient R x) := by
  apply g.bound h hr
  apply Charts.dimension_bound g h
  intro z
  rw [IsLocallyConstant.apply_eq_of_preconnectedSpace (Charts.constant g) z x,cast_ambient h]

theorem NC.connected [ConnectedSpace R.space] (g : NC R)
    (h : IsComplexSpace R) (hr : Reduced R) : FiniteResolution R := by
  obtain ⟨x⟩ := (inferInstance : Nonempty R.space)
  exact (g.connected_bound h hr x).finite

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
