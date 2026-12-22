module

public import ANNS.ChapterIII.MarkedPointTailSimple

/-! # ANNS III.2.71–72. Transferring discrete terminal loci through the trace -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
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

variable {t : Route q k} {H : FiniteIdeal L}

theorem FiniteIdeal.discrete_image (M : FiniteIdeal R)
    {X : Set M.ideal.object.space} (w : _root_.IsDiscrete X) :
    _root_.IsDiscrete (M.ideal.inclusionMap.val.base '' X) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨U,hu,e⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp w p hp
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hu
  refine ⟨V,hV,Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨(e.ge (mem_singleton p)).1,p,hp,rfl⟩)⟩
  rintro _ ⟨hv,y,hy,rfl⟩
  exact congrArg Subtype.val (show y = p from e.le ⟨hv,hy⟩)

theorem CoefficientTransform.point_tail (c : CoefficientTransform A n M C)
    (v : Dense (C.pull M.ideal.inclusionMap).ideal.supportᶜ)
    (w : PointTail (C.pull M.ideal.inclusionMap) (factorial (n+1))) :
    PointTail A (n+1) := by
  constructor
  intro T π k r D f p
  obtain ⟨N,E,q,s,u,_,t⟩ := c.induced_sequence v f
  rw [← u.image]
  exact N.discrete_image (w.discrete t p)

theorem PointTail.curve (g : IsComplexManifold R) (hd : ∀ x, localDim R x ≤ 1)
    (hn : 0 < n) (v : Dense A.ideal.supportᶜ) : PointTail A n := by
  constructor
  intro T π k r D f _
  have d : ∀ y, localDim T y ≤ 1 := fun y => (r.localDim g y).le.trans (hd _)
  exact (Resolution.Curve.thin (example_2_31_i (r.manifold g)) d
    (analytic_locus (r.manifold g) D.finite n) (dense_locus (f.follow.dense v) hn)).1

theorem ContactChart.point_tail (a : ContactChart A n M C)
    (hd : ∀ x, localDim R x ≤ 2) : PointTail A (n+1) := by
  have c := a.data
  rcases a.cases with w|w
  · exact PointTail.congr (simple_equiv c.manifold c.contact.maximal_succ (Nat.succ_pos _)
      c.equation (w.antisymm c.subset)) (c.equation.point_tail c.manifold)
  apply c.point_tail w
  apply PointTail.curve c.space _ (factorial_pos _) w
  simpa using c.equation.dim_le c.manifold (d := 1) (by simpa using hd)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
