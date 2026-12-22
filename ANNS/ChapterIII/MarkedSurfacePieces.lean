module

public import ANNS.ChapterIII.MarkedSurfaceEquation

/-! # ANNS III.2.71–72. Cartier centres supported on a union of components of a smooth hypersurface -/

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

variable {F₀ : Set R.space} {W' : Set M.ideal.object.space}

theorem same_codim_at (e : Z =ᶠ[𝓝 x] K) :
    Codimension.atPoint R Z x = Codimension.atPoint R K x := by
  rw [Codimension.atPoint,Codimension.atPoint,Codimension.inside,Codimension.inside,
    setGerm_eq.mpr e]

theorem SimpleEquation.component_stage (g : IsComplexManifold R) (w : SimpleEquation M)
    (u : Smooth R F₀) (t : F₀ ⊆ M.ideal.support) (c : IsClosed (M.ideal.support \ F₀)) :
    ∃ (b : Stage (𝟙 R) F₀) (a : AlongCenter M.ideal F₀ 1),
      SimpleEquation (M.up b a) ∧ (M.up b a).ideal.support = M.ideal.support \ F₀ := by
  have h : PureCodim R F₀ 1 := by
    intro x hx
    have e : F₀ =ᶠ[𝓝 x] M.ideal.support := by
      filter_upwards [c.isOpen_compl.mem_nhds (show x ∉ M.ideal.support \ F₀ from
        fun v => v.2 hx)] with y hy
      exact ⟨fun v => t v, fun v => Classical.byContradiction fun d => hy ⟨v,d⟩⟩
    rw [same_codim_at e]
    exact w.codimension g x (t hx)
  have b := cartier_stage g u ((w.order.dense g M.finite).mono (compl_subset_compl.mpr t))
    (invertible_hypersurface ⟨g,u.1,h⟩)
  have a := (centre_iff g M.finite u (n := 1)).mpr (t.trans (locus_one _).ge)
  refine ⟨b,a,w.up b g a,?_⟩
  rw [← strict_equation g b w a]
  exact c.closure_eq

theorem SimpleEquation.clopen_stage (g : IsComplexManifold R) (w : SimpleEquation M)
    (e : IsClopen W') :
    ∃ (b : Stage (𝟙 R) (M.ideal.inclusionMap.val.base '' W'))
      (a : AlongCenter M.ideal (M.ideal.inclusionMap.val.base '' W') 1),
      SimpleEquation (M.up b a) ∧
      (M.up b a).ideal.support = M.ideal.support \ M.ideal.inclusionMap.val.base '' W' :=
  w.component_stage g (smooth_image M (smooth_clopen (w.manifold g) e))
    (inside_ambient M _) (closed_remainder M e.isOpen)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
