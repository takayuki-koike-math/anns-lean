module

public import ANNS.ChapterIII.MarkedStrictEquation

/-! # ANNS III.2.71–72. Smooth strict transforms contain the marked locus throughout the sequence -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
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
variable {p : Ω}

variable {A B C H₁ : FiniteIdeal R} {D E F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}

namespace Route

def strictImage : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} → Route π k →
    Set R.space → Set T.space
  | _,_,_,_,@Route.chart _ _ i _,W => i.val.base ⁻¹' W
  | _,_,_,_,@Route.blow _ _ t Z _,W => strict t Z W
  | _,_,_,_,.comp u v,W => v.strictImage (u.strictImage W)

theorem Follow.simple (f : r.Follow A 1 D) (h : IsComplexManifold R) (w : SimpleEquation A) :
    SimpleEquation D ∧ r.strictImage A.ideal.support = D.ideal.support := by
  induction r with
  | chart i =>
    rw [show D = A.pull i from f]
    exact ⟨w.pull i,(extend_support i A.ideal).symm⟩
  | blow t =>
    obtain ⟨a,rfl⟩ := f
    exact ⟨w.up t h a,strict_equation h t w a⟩
  | comp r s ih il =>
    obtain ⟨C,u,v⟩ := f
    obtain ⟨b,e⟩ := ih u h w
    rw [strictImage,e]
    exact il v (r.manifold h) b

theorem Follow.hypersurface (f : r.Follow A (1+n) D) (e : Contact h A n B) :
    Smooth T (r.strictImage B.ideal.support) ∧ PureCodim T (r.strictImage B.ideal.support) 1 ∧
      locus D.ideal (1+n) ⊆ r.strictImage B.ideal.support ∧
      ∃ E, r.Follow B 1 E ∧ Contact (r.manifold h) D n E ∧
        E.ideal = vanishing T (r.strictImage B.ideal.support) := by
  obtain ⟨E,g,c⟩ := f.contact e
  obtain ⟨w,u⟩ := g.simple h e.toSimpleEquation
  rw [u]
  exact ⟨w.smooth (r.manifold h),w.codimension (r.manifold h),c.subset,E,g,c,
    (w.reduced (r.manifold h)).symm⟩

end Route

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
