module

public import ANNS.ChapterIII.DepthOpen

/-! # ANNS III.2.71–72. Counting analytic branches by representatives and invariance under open immersion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Depth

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

theorem number_by_sets {H : Set (SetGerm R x)} {K : Set (SetGerm T y)}
    (F : Set R.space → Set T.space)
    (eq : ∀ E G, setGerm R x E = setGerm R x G ↔ setGerm T y (F E) = setGerm T y (F G))
    (into : ∀ E, setGerm R x E ∈ H → setGerm T y (F E) ∈ K)
    (onto : ∀ G, setGerm T y G ∈ K → ∃ E, setGerm R x E ∈ H ∧
      setGerm T y (F E) = setGerm T y G) :
    H.ncard = K.ncard := by
  choose u hu using fun Q : SetGerm R x => Branches.representative Q
  refine ncard_congr (fun Q _ => setGerm T y (F (u Q))) ?_ ?_ ?_
  · intro Q hq
    exact into _ (by rwa [hu])
  · intro Q P _ _ he
    exact (hu Q).symm.trans (((eq _ _).mpr he).trans (hu P))
  intro P hp
  obtain ⟨G,rfl⟩ := Branches.representative P
  obtain ⟨E,he,hg⟩ := onto G hp
  exact ⟨_,he,((eq _ _).mp (hu _)).trans hg⟩

theorem count_open (c : T ⟶ R) [hc : LocallyRingedSpace.IsOpenImmersion c.val]
    (h : IsComplexSpace R) (k : IsComplexSpace T) (y : T.space) :
    count R (c.val.base y) = count T y := by
  apply number_by_sets (fun E => c.val.base ⁻¹' E)
  · intro E G
    rw [le_antisymm_iff,le_antisymm_iff,open_le c,open_le c]
  · intro E
    exact (component_open c y univ E h k).mp
  intro G hg
  have e : c.val.base ⁻¹' (c.val.base '' G) = G := preimage_image_eq G hc.base_open.injective
  exact ⟨_,(component_open c y univ (c.val.base '' G) h k).mpr (by rw [e]; exact hg),by rw [e]⟩

def atLeast (R : LocRingSpC) (k : ℕ) : Set R.space := {x | k ≤ count R x}

theorem atLeast_open (c : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion c.val]
    (h : IsComplexSpace R) (k : IsComplexSpace T) (n : ℕ) :
    c.val.base ⁻¹' atLeast R n = atLeast T n :=
  Set.ext fun p => by
    change n ≤ count R (c.val.base p) ↔ n ≤ count T p
    rw [count_open c h k p]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Depth
