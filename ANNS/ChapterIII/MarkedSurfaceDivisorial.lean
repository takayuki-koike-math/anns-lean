module

public import ANNS.ChapterIII.MarkedSurfaceDecrease
public import ANNS.ChapterIII.SurfaceBoundaryNext

/-! # ANNS III.2.71–72. Reducing maximum order to a smooth hypersurface over the compactum -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3300000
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

def DivisorialOver (h : IsComplexManifold R) (Z : Set R.space) (A : FiniteIdeal R)
    (n : ℕ) (K : Set R.space) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k) (D : FiniteIdeal T),
    r.Unrestricted ∧ r.Follow A n D ∧ Simple T (r.boundary h Z) ∧
      π.val.base '' Higher D n ⊆ Kᶜ

namespace DivisorialOver

theorem start (s : Simple R Z) (v : FullBound A n (K ∩ Higher A n) 0) :
    DivisorialOver h Z A n K := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
  refine ⟨R,_,0,.chart (𝟙 R),A,iso_over (example_2_31_i h) (example_2_31_i h)
    (Components.manifold_reduced h) (Components.manifold_reduced h) (Iso.refl R),
    A.pull_id.symm,?_,?_⟩
  · rw [Route.boundary_chart]
    exact s
  rintro _ ⟨x,hx,rfl⟩ ht
  exact FullBound.zero_iff.mp v hx.1 ⟨ht,hx⟩

theorem prepend (p : r.Unrestricted) (t : r.Follow A n D)
    (w : DivisorialOver (r.manifold h) (r.boundary h Z) D n (π.val.base ⁻¹' K)) :
    DivisorialOver h Z A n K := by
  obtain ⟨S,ρ,d,s,P,v,f,b,u⟩ := w
  refine ⟨S,_,k+d,r.comp s,P,⟨p,v⟩,t.comp f,by rwa [Route.boundary_comp],?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact u ⟨y,hy,rfl⟩

theorem of_bound (g : IsComplexManifold R) (hd : ∀ x, localDim R x ≤ 2)
    (z : Simple R Z) (hc : IsCompact K) (a : MaximalOrder A.ideal (n+1))
    (v : FullBound A (n+1) (K ∩ Higher A (n+1)) k) :
    DivisorialOver g Z A (n+1) K := by
  induction k generalizing R with
  | zero => exact start z v
  | succ k ih =>
    generalize em : (Pending A (n+1) K k).ncard = l
    induction l using Nat.strong_induction_on generalizing R with
    | ind l il =>
      rcases eq_empty_or_nonempty (Pending A (n+1) K k) with e | ⟨x,hx⟩
      · exact ih g hd z hc a (Pending.empty.mp e)
      have hn := Nat.succ_pos n
      have ha := a.dense g A.finite
      have H : Dense (locus A.ideal (n+1))ᶜ := ha.mono
        (compl_subset_compl.mpr ((locus_anti A.ideal hn).trans (locus_one _).le))
      have w := a.surface_smooth g hd
      obtain ⟨hp,he⟩ := higher_point g w (hd x) H hx.1.2
      let b : Stage (blowdown g hp) {x} := .point g hp
      have t := (centre_iff g A.finite b.smooth (n := n+1)).mpr
        (singleton_subset_iff.mpr hx.1.2.1)
      obtain ⟨V,U⟩ := FullBound.drop_point g ha hn (FullRegular.surface g hd hn a)
        v hx (higher_finite g w hd H hc) he b t
      rw [em] at U
      have f := Route.blow_follow b t
      apply prepend (r := .blow b) True.intro f
      refine il _ U _ ?_ ?_ (b.over.proper.isCompact_preimage hc) (f.maximum g a) V rfl
      · intro y
        rw [(Route.blow b).localDim g]
        exact hd _
      rw [Route.boundary_blow]
      exact next_boundary g hp z

end DivisorialOver

theorem MaximalOrder.surface_divisorial (g : IsComplexManifold R) (hd : ∀ x, localDim R x ≤ 2)
    (z : Simple R Z) (hc : IsCompact K) (hn : 0 < n) (a : MaximalOrder A.ideal n) :
    DivisorialOver g Z A n K := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  obtain ⟨k,t⟩ := a.surface_bound g hd hc
  exact DivisorialOver.of_bound g hd z hc a (t.mono inter_subset_left)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
