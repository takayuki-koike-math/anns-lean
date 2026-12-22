module

public import ANNS.ChapterIII.SeparationBranches

/-! # ANNS III.2.71–72. Smoothness of a finite union exactly off its pairwise intersections -/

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

theorem point_branch (h : Boundary D) (hz : x ∈ selected D A)
    (hs : SmoothLocus.At R (selected D A) x n) : x ∉ seam D A := by
  obtain ⟨k,_,hk⟩ := covered h
    (hs.irreducible h.space (analytic_germ (h.hypersurface A).2.1 x)) le_rfl
  have hx := (set_le.mp hk).self_of_nhds hz
  have hu (i : ι) (hi : i ∈ A) (hp : x ∈ D i) : i = k := by
    by_contra e
    apply incomparable h hp hx e
    exact le_trans ((set_le (B := selected D A)).mpr (Eventually.of_forall fun _ hq => ⟨i,hi,hq⟩)) hk
  rintro ⟨i,hi,j,hj,hne,h₁,h₂⟩
  exact hne ((hu i hi h₁).trans (hu j hj h₂).symm)

theorem single_near (h : Boundary D) (hi : i ∈ A) (hx : x ∈ D i) (hn : x ∉ seam D A) :
    selected D A =ᶠ[𝓝 x] D i := by
  have h' (j : A) : ∀ᶠ z in 𝓝 x, z ∈ D j.val → z ∈ D i := by
    by_cases e : i = j.val
    · subst i
      exact Eventually.of_forall fun _ => id
    have ht : x ∉ D j.val := fun t => hn ⟨i,hi,j.val,j.property,e,hx,t⟩
    filter_upwards [(h.closed j.val).isOpen_compl.mem_nhds ht] with z hz
    exact fun t => (hz t).elim
  filter_upwards [eventually_all.mpr h'] with z hz
  exact ⟨fun ⟨j,hj,t⟩ => hz ⟨j,hj⟩ t,fun t => ⟨i,hi,t⟩⟩

theorem smooth_iff (h : Boundary D) (hx : x ∈ selected D A) :
    (∃ n, SmoothLocus.At R (selected D A) x n) ↔ x ∉ seam D A := by
  refine ⟨fun ⟨_,hm⟩ => point_branch h hx hm,fun hn => ?_⟩
  obtain ⟨i,hi,hx⟩ := hx
  obtain ⟨n,hs⟩ := (h.one i).1.2 x hx
  exact ⟨n,(SmoothLocus.congr (single_near h hi hx hn)).mpr hs⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
