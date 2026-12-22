module

public import ANNS.ChapterIII.MarkedExtendAway

/-! # ANNS III.2.71–72. Joining two sequences when the charts overlap away from the cosupport -/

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

theorem analytic_piece (h : AnalyticSubset R Z) (u : IsOpen W₀) (v : IsOpen Q)
    (a : Z ⊆ W₀ ∪ Q) (w : Disjoint Q (Z ∩ W₀)) :
    AnalyticSubset R (Z ∩ W₀) := by
  apply Branches.analytic_all.mpr
  intro x
  by_cases p : x ∈ W₀
  · have e : Z ∩ W₀ =ᶠ[𝓝 x] Z := by
      filter_upwards [u.mem_nhds p] with y hy
      exact ⟨And.left,fun t => ⟨t,hy⟩⟩
    rw [setGerm_eq.mpr e]
    exact Branches.analytic_germ h x
  have e : Z ∩ W₀ =ᶠ[𝓝 x] (∅ : Set R.space) := by
    have f : x ∈ Zᶜ ∪ Q := or_iff_not_imp_left.mpr fun s =>
      (a (not_not.mp s)).resolve_left p
    filter_upwards [((analytic_closed h).isOpen_compl.union v).mem_nhds f] with y hy
    apply iff_of_false _ (notMem_empty _)
    intro t
    exact hy.elim (fun z => z t.1) (fun z => disjoint_left.mp w z t)
  rw [setGerm_eq.mpr e]
  exact Branches.analytic_germ (empty_analytic R) x

theorem Clears.join (i : S ⟶ R) (j : L ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion j.val]
    (g : IsComplexManifold R) (h : locus A.ideal n ⊆ range i.val.base ∪ range j.val.base)
    (z : Disjoint (range j.val.base) (locus A.ideal n ∩ range i.val.base))
    (a : Clears (A.pull i) n univ k) (b : Clears (A.pull j) n univ d) :
    Clears A n univ (k+d) := by
  have e := analytic_piece (analytic_locus g A.finite n)
    (embedding i).isOpen_range (embedding j).isOpen_range h z
  obtain ⟨T,π,r,D,p,f,u,v,w⟩ :=
    a.extend_part i g e inter_subset_right (fun x hx => ⟨hx,x,rfl⟩)
  apply Clears.prepend p f
  rw [preimage_univ]
  exact b.after_steps j g u f v z (fun y hy => (h (w hy).1).resolve_left (w hy).2)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
