module

public import ANNS.ChapterIII.MarkedChangeCentre

/-! # ANNS III.2.71–72. Lifting prescribed representatives, including isomorphisms -/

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
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
variable {e : S ≅ M.ideal.object} {P : FiniteIdeal L} {t : Route q k}

/-- An ambient sequence lifting the lower map, with the terminal space identified
with the strict transform and with the same number of blowup steps. -/
def Lifted (A : FiniteIdeal R) (n : ℕ) (M C : FiniteIdeal R) (e : S ≅ M.ideal.object)
    (q : L ⟶ S) (k : ℕ) (P : FiniteIdeal L) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Route π k) (D N E : FiniteIdeal T)
    (u : L ≅ N.ideal.object), r.Unrestricted ∧ r.Follow A (n+1) D ∧
      r.Follow M 1 N ∧ r.Follow C (factorial (n+1)) E ∧
      u.hom ≫ N.ideal.inclusionMap ≫ π = q ≫ e.hom ≫ M.ideal.inclusionMap ∧
      P = (E.pull N.ideal.inclusionMap).pull u.hom

namespace CoefficientTransform
variable (c : CoefficientTransform A n M C)
include c

theorem lift_iso (e : S ≅ M.ideal.object) (a : Over q ∅)
    (v : G = (C.pull M.ideal.inclusionMap).pull e.hom) :
    Lifted A n M C e q 0 (G.pull q) := by
  obtain ⟨u,hu⟩ := iso_of_empty a
  obtain ⟨r,h,f⟩ := route_id c.manifold
  refine ⟨_,_,r,A,M,C,u.trans e,h,f _ _,f _ _,f _ _,?_,?_⟩
  · rw [Iso.trans_hom,hu,Category.comp_id,Category.assoc]
  rw [v,Iso.trans_hom,hu,FiniteIdeal.pull_comp]

theorem lift_stage (e : S ≅ M.ideal.object) (t : Stage q W)
    (v : G = (C.pull M.ideal.inclusionMap).pull e.hom)
    (a : AlongCenter G.ideal W (factorial (n+1))) :
    Lifted A n M C e q 1 (G.up t a) := by
  obtain ⟨Z,z,w,hw,g⟩ := move_centre e v t a
  obtain ⟨T,π,b,_⟩ := RegularCenter.step c.manifold (smooth_image M w)
    (c.dense.mono (compl_subset_compl.mpr (inside_ambient M Z)))
  obtain ⟨p,t',d,hE⟩ := c.induced w hw g b
  obtain ⟨u,hu,he⟩ := compare_stage e t' t z
  have hA := (c.centre w).mp g
  refine ⟨T,π,.blow b,_,_,_,u,True.intro,Route.blow_follow b hA,
    Route.blow_follow b (c.along_contact hA),
    Route.blow_follow b (c.along_coefficient b.smooth hA),?_,?_⟩
  · rw [← d,← Category.assoc,hu,Category.assoc]
  rw [hE]
  exact he v g a

end CoefficientTransform

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
