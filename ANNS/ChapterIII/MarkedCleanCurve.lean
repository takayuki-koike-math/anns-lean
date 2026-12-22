module

public import ANNS.ChapterIII.MarkedCleanMaximal

/-! # ANNS III.2.71–72. In local dimension at most one every marked sequence keeps a simple boundary -/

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
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}

theorem Route.boundary_divisor (r : Route π k) (h : IsComplexManifold R)
    (z : Hypersurface R Z) :
    ∃ E : FiniteIdeal T, Modules.Invertible E.ideal.asModule ∧
      E.ideal.support = r.boundary h Z := by
  have w := invertible_hypersurface z
  let M : FiniteIdeal R :=
    ⟨vanishing R Z,(coherent_of_invertible (example_2_31_i h) w).1⟩
  have e : M.ideal.support = Z := support_vanishing z.2.1
  exact ⟨M.pull π * r.exceptionalProduct h,
    FiniteIdeal.mul_invertible ((r.zero M).invertible h w) (r.exceptional_line h),
    by rw [FiniteIdeal.support_mul,FiniteIdeal.support_pull,e,Route.boundary]⟩

theorem Route.boundary_curve (r : Route π k) (h : IsComplexManifold R)
    (hd : ∀ x, Dimension.localDim R x ≤ 1) (z : Hypersurface R Z) : Simple T (r.boundary h Z) := by
  obtain ⟨E,b,e⟩ := r.boundary_divisor h z
  rw [← e]
  apply CurveBlowup.simple (r.manifold h) _ (analytic_support _ E.finite)
    ((nonzero_of_invertible b).dense (r.manifold h) E.finite)
  intro y
  rw [r.localDim h y]
  exact hd _

theorem Clears.curve (v : Clears A n K k) (h : IsComplexManifold R)
    (hd : ∀ x, Dimension.localDim R x ≤ 1) (z : Hypersurface R Z) :
    Clean h Z A n K k := by
  obtain ⟨T,π,r,D,p,t,g⟩ := v
  exact ⟨T,π,r,D,p,t,r.boundary_curve h hd z,g⟩

theorem MaximalOrder.curve_one (a : MaximalOrder A.ideal n) (h : IsComplexManifold R)
    (hd : ∀ x, Dimension.localDim R x ≤ 1) (z : Hypersurface R Z) (hn : 0 < n) :
    Clean h Z A n univ 1 := by
  have v : Dense (locus A.ideal n)ᶜ := (a.dense h A.finite).mono
    (compl_subset_compl.mpr ((locus_anti A.ideal hn).trans (locus_one _).le))
  have b := curve_stage h hd (analytic_locus h A.finite n) v
  have e := (centre_iff h A.finite b.smooth (n := n)).mpr (Subset.refl _)
  apply Clears.curve _ h hd z
  refine ⟨R,_,Route.blow b,_,True.intro,Route.blow_follow b e,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _
  have t : x ∈ locus A.ideal n := e.locus_up h A.finite b hx
  exact a x (locus_anti A.ideal (show n+1 ≤ n+n by omega) (e.id_add b t hx))

theorem clean_one : CleanMaximal 1 := by
  intro R h Z A n K z hd _ hn a
  exact ((a.curve_one h hd z.1.1 hn).mono (subset_univ K)).near

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
