module

public import ANNS.ChapterIII.MarkedMix
public import ANNS.ChapterIII.SurfaceDescentOrderPoint

/-! # ANNS III.2.71–72. Finite upper bounds and attained maxima on compact subsets -/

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
variable {p : Ω}

open ANNS.ChapterIII.VanishingOrder SurfaceDescent
variable {A B : FiniteIdeal R} {K : Set R.space}

/-- The mark bounds the order everywhere, also when the order locus is empty. -/
def MaximalOrder (I : DefiningIdeal R) (n : ℕ) : Prop :=
  ∀ x, x ∉ locus I (n+1)

theorem MaximalOrder.pull (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (g : MaximalOrder I n) : MaximalOrder (extendIdeal i I) n := by
  intro y
  rw [locus_open]
  exact g _

theorem MaximalOrder.exact (a : MaximalOrder I n) (e : x ∈ locus I n) :
    HasOrder (I.atPoint x) n := ⟨e,a x⟩

theorem MaximalOrder.restrict_iff (U : Opens R.space) :
    MaximalOrder (extendIdeal (inclusion R U) I) n ↔ (U : Set R.space) ⊆ (locus I (n+1))ᶜ := by
  unfold MaximalOrder
  rw [locus_open]
  exact ⟨fun g x hx => g ⟨x,hx⟩,fun g y => g y.property⟩

variable (h : IsComplexManifold R) (a : LocallyFinitelyGenerated I.asModule)
include h a

theorem bounded_near (hc : IsCompact K) (g : ∀ x ∈ K, I.atPoint x ≠ ⊥) :
    ∃ n : ℕ, K ⊆ (locus I (n+1))ᶜ := by
  have v : Monotone (fun n : ℕ => (locus I (n+1))ᶜ) :=
    fun _ _ e => compl_subset_compl.mpr (locus_anti I (Nat.succ_le_succ e))
  apply hc.elim_directed_cover _ (fun n => (analytic_closed (analytic_locus h a (n+1))).isOpen_compl)
    _ v.directed_le
  intro x hx
  have := ((corollary_2_5 h).2 x).1
  obtain ⟨m,hm⟩ := has_order (g x hx)
  exact mem_iUnion.mpr ⟨m,hm.sharp⟩

theorem maximum_near (hc : IsCompact K) (he : K.Nonempty) (g : ∀ x ∈ K, I.atPoint x ≠ ⊥) :
    ∃ (n : ℕ) (U : Opens R.space), K ⊆ U ∧
      MaximalOrder (extendIdeal (inclusion R U) I) n ∧ ∃ x ∈ K, x ∈ locus I n := by
  have w := bounded_near h a hc g
  let n := Nat.find w
  let U : Opens R.space := ⟨_,(analytic_closed (analytic_locus h a (n+1))).isOpen_compl⟩
  refine ⟨n,U,Nat.find_spec w,(MaximalOrder.restrict_iff U).mpr (Subset.rfl),?_⟩
  change ∃ x ∈ K, x ∈ locus I (Nat.find w)
  generalize e : Nat.find w = m
  cases m with
  | zero =>
    rw [locus_zero]
    exact ⟨he.choose,he.choose_spec,mem_univ _⟩
  | succ k =>
    have r := Nat.find_min w (show k < Nat.find w by omega)
    by_contra! hx
    exact r hx

theorem maximum_of_dense (hc : IsCompact K) (he : K.Nonempty) (g : Dense I.supportᶜ) :
    ∃ (n : ℕ) (U : Opens R.space), K ⊆ U ∧
      MaximalOrder (extendIdeal (inclusion R U) I) n ∧ ∃ x ∈ K, x ∈ locus I n :=
  maximum_near h a hc he fun x _ => stalk_ne_bot g (I.finite_iff.mp a x)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
