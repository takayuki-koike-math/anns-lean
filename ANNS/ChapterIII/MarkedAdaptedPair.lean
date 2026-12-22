module

public import ANNS.ChapterIII.MarkedAdaptedCartier

/-! # ANNS III.2.71–72. Reducing contact with the boundary by adapted point blowups. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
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

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

theorem point_respects (b : Stage π {x}) : Respects R Z {x} := by
  apply Respects.discrete b.over.downstairs
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro _ rfl
  exact ⟨univ,isOpen_univ,univ_inter _⟩

theorem SimpleEquation.adapted_at (g : IsComplexManifold R) (w : SimpleEquation M)
    (a : SurfacePair R M.ideal.support Z K₀) (e : K ∩ (M.ideal.support ∩ Z) ⊆ K₀)
    (hb : ContactBound R M.ideal.support Z K₀ 0) : AdaptedResolution Z M 1 K := by
  obtain ⟨U,t,v⟩ := union_simple_window (K := K) g (w.simple g) a.boundary
    (fun x hx => ⟨a.surface _ (e hx),a.simple (e hx) (Or.inl hx.2.1)
      (contact_zero hb (e hx))⟩)
  let i := inclusion R U
  apply AdaptedResolution.shrink i (by rw [OpenLift.incl_range]; exact t)
  apply (w.pull i).adapted_clear (OpenRestriction.manifold i g)
  rw [M.support_pull,← preimage_union]
  exact v.1

theorem SimpleEquation.adapted_pair (g : IsComplexManifold R) (w : SimpleEquation M)
    (a : SurfacePair R M.ideal.support Z K₀) (e : K ∩ (M.ideal.support ∩ Z) ⊆ K₀)
    (hb : ContactBound R M.ideal.support Z K₀ n) : AdaptedResolution Z M 1 K := by
  induction n generalizing R with
  | zero => exact w.adapted_at g a e hb
  | succ n ih =>
    generalize he : (aboveContact R M.ideal.support Z K₀ n).ncard = k
    induction k using Nat.strong_induction_on generalizing R with
    | ind k hk =>
      rcases (aboveContact R M.ideal.support Z K₀ n).eq_empty_or_nonempty with h|⟨x,hx⟩
      · exact ih g w a e (contact_lower h)
      have hp : a.curve.1.chart.dimension x = 1+1 :=
        a.curve.1.chart.dimension_iff.mpr (a.surface x hx.1)
      have hl := a.decrease hb hx hp
      rw [he] at hl
      have hm := a.at_meet hx.2.1
      let π := blowdown a.curve.1 hp
      let b : Stage π {x} := .point a.curve.1 hp
      have c := (centre_iff g M.finite b.smooth (n := 1)).mpr
        (singleton_subset_iff.mpr ((locus_one _).ge hm.1))
      have u := a.transform hp hm
      have v := a.update hb hx hp
      have f := strict_equation g b w c
      rw [f] at u v hl
      apply AdaptedResolution.blow b c (point_respects b)
      rw [union_eq_self_of_subset_right (singleton_subset_iff.mpr hm.2)]
      refine hk _ hl (RegularCenter.manifold g b) (w.up b g c) u ?_ v rfl
      intro y hy
      apply e
      refine ⟨hy.1,?_,hy.2.2⟩
      have t : π.val.base y ∈ locus M.ideal 1 :=
        c.locus_up g M.finite b ((locus_one _).ge hy.2.1)
      exact (locus_one _).le t


theorem SimpleEquation.adapted_surface (g : IsComplexManifold R) (w : SimpleEquation M)
    (hd : ∀ x, localDim R x ≤ 2) (z : Simple R Z) (hc : IsCompact K) :
    AdaptedResolution Z M 1 K := by
  apply w.adapted_of_separate g z.1
  intro N t e
  have a := t.pair g hd z hc e
  obtain ⟨d,v⟩ := a.bound
  exact t.adapted_pair g a Subset.rfl v

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
