module

public import ANNS.ChapterIII.MarkedSurfaceCommon
public import ANNS.ChapterIII.SurfaceNormalNearby

/-! # ANNS III.2.71–72. Simple crossings of the union near the compactum from tests only on the intersection -/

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

open SurfaceDescent.Curve
variable {P₀ : Set R.space}

theorem union_hypersurface (g : IsComplexManifold R) (w : Hypersurface R Z)
    (v : Hypersurface R Z₀) : Hypersurface R (Z ∪ Z₀) := by
  let M : FiniteIdeal R := ⟨vanishing R Z,finite_vanishing (example_2_31_i g) w.2.1⟩
  let N : FiniteIdeal R := ⟨vanishing R Z₀,finite_vanishing (example_2_31_i g) v.2.1⟩
  have f : M.ideal.support = Z := support_vanishing w.2.1
  have t : N.ideal.support = Z₀ := support_vanishing v.2.1
  have h : Modules.Invertible (M*N).ideal.asModule :=
    FiniteIdeal.mul_invertible (A := M) (B := N) (invertible_hypersurface w)
      (invertible_hypersurface v)
  have e := support_of_invertible g h
  rwa [FiniteIdeal.support_mul,f,t] at e

theorem union_remaining (w : Simple R Z) (v : Simple R Z₀) :
    remaining R (Z ∪ Z₀) ⊆ Z ∩ Z₀ := by
  rintro x ⟨hx,hy⟩
  constructor
  · by_contra hn
    apply hy
    rw [union_comm]
    exact simple_join v.1.1.2.1 w.1.1.2.1 hn (of_simple v (hx.resolve_left hn))
  by_contra hn
  exact hy (simple_join w.1.1.2.1 v.1.1.2.1 hn (of_simple w (hx.resolve_right hn)))

theorem union_simple_window (g : IsComplexManifold R) (w : Simple R Z) (v : Simple R Z₀)
    (u : ∀ x ∈ K ∩ (Z ∩ Z₀), ModeledAt R x 2 ∧ SimpleAt R (Z ∪ Z₀) x) :
    ∃ U : Opens R.space, K ⊆ U ∧ Simple (R.restrict U) ((inclusion R U).val.base ⁻¹' (Z ∪ Z₀)) := by
  let D := remaining R (Z ∪ Z₀)
  have b := union_hypersurface g w.1.1 v.1.1
  have s : K ⊆ (closure D)ᶜ := by
    intro x hx hy
    have h : x ∈ Z ∩ Z₀ := closure_minimal (union_remaining w v)
      ((analytic_closed w.1.1.2.1).inter (analytic_closed v.1.1.2.1)) hy
    obtain ⟨d,f⟩ := u x ⟨hx,h⟩
    have e := prepared_near g b.2.1 (g.chart.dimension_iff.mpr d) (Or.inr f.1)
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hy _ e
    exact hz'.2 ((hz hz').symm ▸ f)
  let U : Opens R.space := ⟨_,(isClosed_closure (s := D)).isOpen_compl⟩
  let i := inclusion R U
  let t := OpenRestriction.manifold i g
  have r := support_of_invertible t (invertible_pull i (invertible_hypersurface b))
  rw [extend_support,support_vanishing b.2.1] at r
  refine ⟨U,s,simple_of_points r ?_⟩
  intro y hy
  apply SimpleAt.open_pull (y := y) i (example_2_31_i g) (example_2_31_i t) b.2.1
  by_contra hn
  exact y.property (subset_closure (show i.val.base y ∈ D from ⟨hy,hn⟩))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
