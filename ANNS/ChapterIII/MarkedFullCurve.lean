module

public import ANNS.ChapterIII.MarkedFullDescent

/-! # ANNS III.2.71–72. Uniform bounds for all representatives on one-dimensional manifolds -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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
variable {W : Set M.ideal.object.space}
variable {K : Set R.space}
open Dimension

theorem curve_blow_open (g : IsComplexManifold R) (d : ∀ x, localDim R x ≤ 1)
    (b : Stage π Z) : LocallyRingedSpace.IsOpenImmersion π.val := by
  have t := curve_stage g d b.smooth.1 b.over.downstairs
  obtain ⟨e,he,_⟩ := (RegularCenter.universal b).unique (RegularCenter.universal t)
  rw [Category.comp_id] at he
  rw [← he]
  exact iso_open e

theorem AlongCenter.order_add [LocallyRingedSpace.IsOpenImmersion π.val]
    (b : Stage π Z) (a : AlongCenter A.ideal Z n)
    (hx : π.val.base y ∈ Z) (v : y ∈ locus (A.up b a).ideal d) :
    π.val.base y ∈ locus A.ideal (d+n) := by
  have h : y ∈ (exceptional π Z).support := (exceptional_support b).ge hx
  change y ∈ π.val.base ⁻¹' locus A.ideal (d+n)
  rw [← A.locus_pull π]
  change (A.pull π).atPoint y ≤ _ ^ (d+n)
  rw [FiniteIdeal.total b a,Nat.add_comm,pow_add]
  exact mul_le_mul' (Ideal.pow_right_mono
    (le_maximalIdeal ((exceptional π Z).mem_support.mp h)) _) v

theorem FullBound.curve (g : IsComplexManifold R) (d : ∀ x, localDim R x ≤ 1)
    (v : locus A.ideal (n*(k+1)) ⊆ Kᶜ) : FullBound A n K k := by
  induction k generalizing R with
  | zero =>
    rw [Nat.mul_one] at v
    exact zero_iff.mpr v
  | succ k ih =>
    rw [FullBound]
    intro T π b a
    let _ := curve_blow_open g d b
    apply ih (RegularCenter.manifold g b)
    · intro y
      rw [(Route.blow b).localDim g]
      exact d _
    intro y hy
    have u : y ∈ locus (A.up b a).ideal n :=
      locus_anti _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hy
    have t : π.val.base y ∈ locus A.ideal n := a.locus_up g A.finite b u
    rw [Nat.mul_succ] at v
    exact v (a.order_add b t hy)

theorem curve_uniform (g : IsComplexManifold R) (d : ∀ x, localDim R x ≤ 1)
    (v : Dense A.ideal.supportᶜ) (hn : 0 < n) (hc : IsCompact K) :
    ∃ k, FullBound A n K k := by
  obtain ⟨k,w⟩ := bounded_near g A.finite hc fun x _ =>
    stalk_ne_bot v (A.ideal.finite_iff.mp A.finite x)
  refine ⟨k,FullBound.curve g d (fun x hx u => w u ?_)⟩
  exact locus_anti _ (Nat.le_mul_of_pos_left _ hn) hx

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
