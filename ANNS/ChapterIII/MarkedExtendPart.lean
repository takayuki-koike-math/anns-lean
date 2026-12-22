module

public import ANNS.ChapterIII.MarkedExtendSupport

/-! # ANNS III.2.71–72. Extend a clearing sequence over a relatively open and closed piece of the cosupport -/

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
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {t : Route q k} {H : FiniteIdeal L}

theorem Clears.extend_part (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (g : IsComplexManifold R) (hz : AnalyticSubset R Z)
    (hs : Z ⊆ range i.val.base) (w : i.val.base ⁻¹' locus A.ideal n ⊆ i.val.base ⁻¹' Z)
    (a : Clears (A.pull i) n univ k) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Route π k) (D : FiniteIdeal T),
      r.Unrestricted ∧ r.Follow A n D ∧ Steps π Z k ∧
      (r.exceptionalProduct g).ideal.support ⊆ π.val.base ⁻¹' Z ∧
      locus D.ideal n ⊆ π.val.base ⁻¹' (locus A.ideal n \ range i.val.base) := by
  obtain ⟨L,q,t,H,p,f,u⟩ := a
  obtain ⟨T,π,Y,r,e,s,h⟩ := Route.extend_aux p f i g hz hs ((A.locus_pull i n).le.trans w)
  obtain ⟨D,v,rfl⟩ := e.along f
  refine ⟨T,π,r,D,e.free,v,s,h,fun y hy => ⟨v.loci g hy,?_⟩⟩
  intro d
  obtain ⟨x,rfl⟩ := Y.above d
  rw [FiniteIdeal.locus_pull] at u
  exact u ⟨x,hy,rfl⟩ (mem_univ _)

theorem Route.Follow.pull_away (f : r.Follow A n D) (g : IsComplexManifold R)
    (j : L ⟶ T) (w : Disjoint (range j.val.base) (r.exceptionalProduct g).ideal.support) :
    D.pull j = A.pull (j ≫ π) := by
  have z : (r.exceptionalProduct g).pull j = 1 := by
    apply (FiniteIdeal.one_iff _).mp
    rw [locus_one,FiniteIdeal.support_pull]
    exact eq_empty_iff_forall_notMem.mpr fun x => disjoint_left.mp w ⟨x,rfl⟩
  rw [FiniteIdeal.pull_comp,f.total g,FiniteIdeal.pull_mul,FiniteIdeal.pull_pow,z,one_pow,one_mul]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
