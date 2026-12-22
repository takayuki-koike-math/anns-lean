module

public import ANNS.ChapterIII.MarkedClears

/-! # ANNS III.2.71–72. Descent of the maximum order problem to the contact hypersurface -/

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
variable {K : Set R.space}
variable {q : L ⟶ M.ideal.object} {P : FiniteIdeal L} {t : Route q k}

namespace CoefficientTransform
variable (c : CoefficientTransform A n M C)
include c

theorem clears (g : Clears (C.pull M.ideal.inclusionMap) (factorial (n+1))
    (M.ideal.inclusionMap.val.base ⁻¹' K) k) : Clears A (n+1) K k := by
  obtain ⟨L,q,t,P,p,f,d⟩ := g
  obtain ⟨T,π,r,D,u,w,e⟩ := c.lift_image p f
  refine ⟨T,π,r,D,u,w,?_⟩
  rw [e,image_subset_iff,preimage_compl]
  exact d

theorem global (g : Clears (C.pull M.ideal.inclusionMap) (factorial (n+1)) univ k) :
    Clears A (n+1) univ k :=
  c.clears (by rwa [preimage_univ])

theorem full (d : locus (C.pull M.ideal.inclusionMap).ideal (factorial (n+1)) = univ) :
    Clears A (n+1) univ 1 := by
  obtain ⟨T,π,b,a,e⟩ := c.clear_full d
  exact Clears.global_iff.mpr ⟨T,π,.blow b,True.intro,_,Route.blow_follow b a,e⟩

theorem order_drop (g : Clears (C.pull M.ideal.inclusionMap) (factorial (n+1)) univ k) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Route π k) (D : FiniteIdeal T),
      r.Unrestricted ∧ r.Follow A (n+1) D ∧ Steps π (locus A.ideal (n+1)) k ∧
      Over π (locus A.ideal (n+1)) ∧ IsComplexManifold T ∧ MaximalOrder D.ideal n := by
  obtain ⟨T,π,r,p,D,f,v⟩ := Clears.global_iff.mp (c.global g)
  have h := c.manifold
  have u := f.steps h p
  have m := u.over (analytic_locus h A.finite _)
    (c.dense.mono (compl_subset_compl.mpr c.subset))
  exact ⟨T,π,r,D,p,f,u,m,r.manifold h,fun y => by rw [v]; exact notMem_empty y⟩

end CoefficientTransform

theorem Contact.clears (w : Contact h A n M)
    (g : Clears ((A.coefficient h n).pull M.ideal.inclusionMap) (factorial (n+1))
      (M.ideal.inclusionMap.val.base ⁻¹' K) k) : Clears A (n+1) K k :=
  (CoefficientTransform.start w).clears g

theorem Contact.reduce (w : Contact h A n M) (hd : ∀ x : R.space, ModeledAt R x (d+1)) :
    let P := (A.coefficient h n).pull M.ideal.inclusionMap
    IsComplexManifold M.ideal.object ∧ (∀ y, ModeledAt M.ideal.object y d) ∧
      (locus P.ideal (factorial (n+1)) = univ → Clears A (n+1) univ 1) ∧
      ∀ (K : Set R.space) (k : ℕ), Clears P (factorial (n+1))
        (M.ideal.inclusionMap.val.base ⁻¹' K) k → Clears A (n+1) K k := by
  have c := CoefficientTransform.start w
  exact ⟨c.space,fun y => c.equation.dim h y (hd _),c.full,fun _ _ => c.clears⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
