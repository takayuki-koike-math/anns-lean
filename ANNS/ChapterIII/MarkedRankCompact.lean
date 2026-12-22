module

public import ANNS.ChapterIII.MarkedRankInduction

/-! # ANNS III.2.71–72. Uniform descent from a rank test only above the compact target -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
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

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {O O' : Type} [CommRing O] [CommRing O'] {I₀ J₀ P₀ : Ideal O} {I₁ : Ideal O'}

def RankTest (g : IsComplexManifold R) (A : FiniteIdeal R) (n : ℕ) (x : R.space) : Prop :=
  ∃ d : ℕ, localDim R x ≤ ↑(d+2) ∧ (A.derived g n).rankAtLeast x (d+1)

theorem RankTest.regular (u : RankTest g A n x) (hx : x ∈ locus A.ideal (n+1)) :
    x ∈ regularRegion A (n+1) := by
  obtain ⟨d,e,h⟩ := u
  exact regular_rank g hx e h

theorem regular_test (g : IsComplexManifold R)
    (w : ∀ x ∈ locus A.ideal (n+1), RankTest g A n x) : RegularMark A (n+1) :=
  regular_of_locus g (fun x hx => (w x hx).regular hx)

theorem rank_near (g : IsComplexManifold R)
    (w : ∀ x ∈ K ∩ locus A.ideal (n+1), RankTest g A n x) :
    ∃ U : Opens R.space, K ⊆ U ∧ RegularMark (A.pull (inclusion R U)) (n+1) :=
  regular_near g (Nat.succ_pos _) (fun x hx => (w x hx).regular hx.2)

theorem RegularMark.full (u : RegularMark A (n+1)) (g : IsComplexManifold R)
    (hc : IsCompact K) : ∃ k, ClearsFull A (n+1) K k :=
  u.termination.realize g (Nat.succ_pos _) (u.order.dense g A.finite) hc

theorem regular_clear_near (g : IsComplexManifold R) (hc : IsCompact K)
    (w : K ∩ locus A.ideal (n+1) ⊆ regularRegion A (n+1)) :
    ∃ (U : Opens R.space) (k : ℕ), K ⊆ U ∧
      MaximalOrder (A.pull (inclusion R U)).ideal (n+1) ∧
      ClearsFull (A.pull (inclusion R U)) (n+1) univ k := by
  obtain ⟨U,v,a⟩ := regular_near g (Nat.succ_pos _) w
  let i := inclusion R U
  have u : K ⊆ range i.val.base := by rw [OpenLift.incl_range]; exact v
  have t := OpenRestriction.manifold i g
  obtain ⟨k,p⟩ := a.full t (compact_preimage_open i u hc)
  obtain ⟨V,hV,f⟩ := p.on_open t
  let j := inclusion (R.restrict U) V
  let _ := comp_open j i
  let W := OpenLift.image (j ≫ i)
  have e : K ⊆ W := by
    intro x hx
    obtain ⟨y,rfl⟩ := u hx
    exact ⟨⟨y,hV hx⟩,rfl⟩
  have h₁ : range (inclusion R W).val.base ⊆ range (j ≫ i).val.base := by
    rw [OpenLift.incl_range]
    exact subset_rfl
  obtain ⟨l,hl,r⟩ := sub_open (inclusion R W) (j ≫ i) h₁
  obtain ⟨T,π,b,D,q,z,s⟩ := f
  obtain ⟨L,ρ,Y,c,y,h⟩ := z.restrict q l
  refine ⟨W,k,e,?_⟩
  rw [← r,FiniteIdeal.pull_comp,FiniteIdeal.pull_comp]
  refine ⟨((a.order.pull j).pull l),L,ρ,c,_,y,h,?_⟩
  rw [projected_pull,← preimage_univ (f := l.val.base),← preimage_compl]
  exact preimage_mono s

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
