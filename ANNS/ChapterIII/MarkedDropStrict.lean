module

public import ANNS.ChapterIII.MarkedDropCuts

/-! # ANNS III.2.71–72. Strict transforms of the selected hypersurfaces along a joint admissible sequence -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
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

theorem Route.Follow.split_cuts (g : IsComplexManifold R) (hn : 0 < n)
    (w : ∀ M ∈ F, SimpleEquation M) (f : r.Follow (A.cuts n F) n D) :
    ∃ B, r.Follow A n B ∧
      (∀ M ∈ F, ∃ N, r.Follow M 1 N ∧ SimpleEquation N ∧
        r.strictImage M.ideal.support = N.ideal.support) ∧
      locus D.ideal n =
        locus B.ideal n ∩ {y | ∀ M ∈ F, y ∈ r.strictImage M.ideal.support} := by
  induction F generalizing D with
  | nil =>
    refine ⟨D,f,by simp,by simp⟩
  | cons M F ih =>
    rw [FiniteIdeal.cuts] at f
    obtain ⟨E,N,v,t,rfl⟩ := f.split_joint g hn
    obtain ⟨B,p,u,e⟩ := ih (fun _ h => w _ (List.mem_cons_of_mem _ h)) v
    obtain ⟨b,d⟩ := t.simple g (w M List.mem_cons_self)
    refine ⟨B,p,?_,?_⟩
    · rw [List.forall_mem_cons]
      exact ⟨⟨N,t,b,d⟩,u⟩
    rw [FiniteIdeal.joint_locus _ _ (r.manifold g) hn,e]
    ext y
    simp only [mem_inter_iff,mem_ofPred_eq,List.forall_mem_cons,d]
    tauto

theorem cuts_preimage (i : S ⟶ R) (F : List (FiniteIdeal R)) :
    {y | ∀ N ∈ F.map (fun M => M.pull i), y ∈ N.ideal.support} =
      i.val.base ⁻¹' {x | ∀ M ∈ F, x ∈ M.ideal.support} := by
  ext y
  simp only [mem_preimage,mem_ofPred_eq,List.forall_mem_map,FiniteIdeal.support_pull]

theorem Route.Follow.cuts_on_open (g : IsComplexManifold R) (hn : 0 < n)
    (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (w : ∀ M ∈ F, SimpleEquation M) {π : T ⟶ S} {r : Route π k}
    (f : r.Follow ((A.cuts n F).pull i) n D) :
    ∃ B, r.Follow (A.pull i) n B ∧
      (∀ M ∈ F, ∃ N, r.Follow (M.pull i) 1 N ∧ SimpleEquation N ∧
        r.strictImage (i.val.base ⁻¹' M.ideal.support) = N.ideal.support) ∧
      locus D.ideal n =
        locus B.ideal n ∩ {y | ∀ M ∈ F, y ∈ r.strictImage (i.val.base ⁻¹' M.ideal.support)} := by
  rw [FiniteIdeal.cuts_pull] at f
  have t : ∀ N ∈ F.map (fun M => M.pull i), SimpleEquation N := by
    rw [List.forall_mem_map]
    exact fun M h => (w M h).pull i
  simpa only [List.forall_mem_map,FiniteIdeal.support_pull] using
    f.split_cuts (OpenRestriction.manifold i g) hn t

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
