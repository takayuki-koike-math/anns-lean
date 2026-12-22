module

public import ANNS.ChapterIII.MarkedExtendPart
public import ANNS.ChapterIII.ResolutionOpenSteps

/-! # ANNS III.2.71–72. Transferring an independent sequence through the unchanged open part -/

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

variable {t : Route q k} {H : FiniteIdeal L}

variable {i' : T ⟶ R} {j' : L ⟶ R} {Q : Set R.space}

theorem Clears.after_steps (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (g : IsComplexManifold R) (u : Steps π Z k) (f : r.Follow A n D)
    (v : (r.exceptionalProduct g).ideal.support ⊆ π.val.base ⁻¹' Z)
    (z : Disjoint (range i.val.base) Z)
    (h : locus D.ideal n ⊆ π.val.base ⁻¹' range i.val.base)
    (a : Clears (A.pull i) n univ d) : Clears D n univ d := by
  obtain ⟨L,q,m,_,s,⟨Y⟩⟩ := restrict_steps u i
  have e : i.val.base ⁻¹' Z = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x => disjoint_left.mp z ⟨x,rfl⟩
  rw [e] at s
  have w := s.over (empty_analytic S) (by simp)
  obtain ⟨p,hp⟩ := iso_of_empty w
  let _ : LocallyRingedSpace.IsOpenImmersion q.val := hp ▸ iso_open p
  apply Clears.extend Y.lift (r.manifold g) (h.trans Y.full.ge)
  have hd : Disjoint (range Y.lift.val.base) (r.exceptionalProduct g).ideal.support := by
    rw [Y.full]
    exact disjoint_left.mpr fun y hy hh => disjoint_left.mp z hy (v hh)
  rw [f.pull_away g Y.lift hd,Y.comm,FiniteIdeal.pull_comp,preimage_univ]
  simpa only [preimage_univ] using a.restrict q

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
