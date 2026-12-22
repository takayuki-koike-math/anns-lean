module

public import ANNS.ChapterIII.MarkedSurfaceDivisorial

/-! # ANNS III.2.71–72. A divisorial maximum-order locus determines the full marked equivalence class -/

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

theorem simple_support (g : IsComplexManifold R) (w : Smooth R Z)
    (e : PureCodim R Z 1) :
    ∃ M : FiniteIdeal R, SimpleEquation M ∧ M.ideal.support = Z := by
  let M : FiniteIdeal R := ⟨vanishing R Z,finite_vanishing (example_2_31_i g) w.1⟩
  have u : M.ideal.support = Z := support_vanishing w.1
  refine ⟨M,(simple_iff g).mpr ?_,u⟩
  rw [u]
  exact ⟨w,e,rfl⟩

theorem MaximalOrder.equation_contact (g : IsComplexManifold R)
    (a : MaximalOrder A.ideal (1+n)) (w : SimpleEquation M)
    (v : M.ideal.support = locus A.ideal (1+n)) :
    Contact g A n M := by
  have u := (centre_iff g A.finite (w.smooth g) (n := 1+n)).mpr v.le
  have e := FiniteIdeal.derived_along (A := A) (n := 1) (d := n) g u
  have he : (A.derived g n).ideal.support = M.ideal.support := by
    rw [← locus_one,A.derived_locus g (by decide : 0 < 1),v]
  refine ⟨w,?_⟩
  intro x
  by_cases hx : x ∈ M.ideal.support
  · have t : HasOrder ((A.derived g n).atPoint x) 1 := by
      have h : MaximalOrder (A.derived g n).ideal 1 := by
        intro y
        rw [A.derived_locus g (by decide : 0 < 1+1),show 1+1+n = 1+n+1 by omega]
        exact a y
      exact h.exact (by rw [locus_one,he]; exact hx)
    obtain ⟨s,_,hs⟩ := (line_iff.mpr w.invertible).generator x
    apply same_linear t ⟨⟨s,hs⟩⟩ (M.ideal.mem_support.mp hx)
    have h := e x
    rwa [pow_one,w.reduced g] at h
  rw [FiniteIdeal.atPoint,FiniteIdeal.atPoint,(A.derived g n).ideal.off_support (by rwa [he])]
  exact le_top

theorem simple_equiv (g : IsComplexManifold R) (a : MaximalOrder A.ideal n) (hn : 0 < n)
    (w : SimpleEquation M) (v : M.ideal.support = locus A.ideal n) :
    Equivalent A n M 1 := by
  apply Dominates.antisymm
  · obtain ⟨m,rfl⟩ : ∃ m, n=1+m := ⟨n-1,by omega⟩
    exact Dominates.derivative g (by decide) (a.equation_contact g w v).inside
  have p : Equivalent (M ^ n) (1*n) M 1 := Equivalent.power M 1 g hn
  rw [one_mul] at p
  have u : A ≤ M ^ n := by
    intro x
    have t := (centre_iff g A.finite (w.smooth g) (n := n)).mpr v.le x
    rw [w.reduced g] at t
    rw [FiniteIdeal.pow_at]
    exact t
  intro T π k D r f
  exact Dominates.trans (Equivalent.dominates (Equivalent.symm p)) (Dominates.inclusion g hn u) f

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
