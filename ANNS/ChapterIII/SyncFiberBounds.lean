module

public import ANNS.ChapterIII.SyncFiberExponent

/-! # ANNS III.2.71–72. Optimal control on full inverse images of neighborhoods of compact sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion


open LocalBlowups
variable {R S T G J L M N P Q : LocRingSpC} {Z K : Set R.space}
    {π : T ⟶ R} {σ : S ⟶ R} {i : G ⟶ R} {q : J ⟶ G} {p : N ⟶ J} {r : M ⟶ N}
    {a : OrderedBlowups π Z} {U : Opens R.space} {t : ℚ} {l : List ℚ}
    {B C E : LowerSet ℚ}
open ANNS.ChapterII.SheafModules LocalCoordinates Principal Fractions Twist
open ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open scoped nonZeroDivisors
variable {A : DefiningIdeal R} {x : R.space} {n : ℕ} {D : Opens (H n)}
variable {F : DefiningIdeal T} {m : ℕ}

namespace ReducedExceptional

theorem fiber_near (h : IsComplexSpace T) (k : IsComplexSpace R)
    (f : LocallyFinitelyGenerated F.asModule) (p : IsProperMap π.val.base)
    (x : R.space) :
    ∀ᶠ y in 𝓝 x, fiberIndex h f p y ≤ fiberIndex h f p x := by
  have c := (analytic_closed (fiber_high_analytic h k f p (fiberIndex h f p x))).isOpen_compl
  exact (c.eventually_mem (show x ∈ {y | fiberIndex h f p x < fiberIndex h f p y}ᶜ from
    lt_irrefl (fiberIndex h f p x))).mono fun _ b => not_lt.mp b

theorem fiber_upper (h : IsComplexSpace T) (k : IsComplexSpace R)
    (f : LocallyFinitelyGenerated F.asModule) (p : IsProperMap π.val.base) :
    UpperSemicontinuous (fiberIndex h f p) := by
  intro x m hm
  exact (fiber_near h k f p x).mono fun _ e => lt_of_le_of_lt e hm

theorem high_locallyFinite (h : IsComplexSpace T) (k : IsComplexSpace R)
    (f : LocallyFinitelyGenerated F.asModule) (p : IsProperMap π.val.base) :
    LocallyFinite (fun m : ℕ => {x | m < fiberIndex h f p x}) := by
  intro x
  refine ⟨{y | fiberIndex h f p y ≤ fiberIndex h f p x},fiber_near h k f p x,
    (Set.finite_Iio (fiberIndex h f p x)).subset ?_⟩
  rintro m ⟨y,hy,b⟩
  exact lt_of_lt_of_le (show m < fiberIndex h f p y from hy)
    (show fiberIndex h f p y ≤ fiberIndex h f p x from b)

theorem full_iff (h : IsComplexSpace T) (f : LocallyFinitelyGenerated F.asModule)
    (p : IsProperMap π.val.base) (K : Set R.space) (m : ℕ) :
    BoundOn F (π.val.base ⁻¹' K) m ↔ ∀ x ∈ K, fiberIndex h f p x ≤ m := by
  constructor
  · intro b x hx
    rw [fiberIndex_le]
    rintro y rfl
    exact b y hx
  intro b y hy
  exact (fiberIndex_le _ _ _ _ _).mp (b _ hy) y rfl

theorem full_window (h : IsComplexSpace T) (k : IsComplexSpace R)
    (f : LocallyFinitelyGenerated F.asModule) (p : IsProperMap π.val.base) (c : IsCompact K) :
    ∃ V : Opens R.space, K ⊆ V ∧ ∀ L : Set R.space, K ⊆ L → L ⊆ V →
      ∀ m, BoundOn F (π.val.base ⁻¹' L) m ↔ compactIndex h f (p.isCompact_preimage c) ≤ m := by
  let n := compactIndex h f (p.isCompact_preimage c)
  let V : Opens R.space := ⟨_,(analytic_closed (fiber_high_analytic h k f p n)).isOpen_compl⟩
  have g := (full_iff h f p K n).mp ((compactIndex_le h f _ _).mp le_rfl)
  have u : BoundOn F (π.val.base ⁻¹' (V : Set R.space)) n :=
    (full_iff h f p V n).mpr fun _ b => not_lt.mp b
  refine ⟨V,fun x hx => not_lt.mpr (g x hx),?_⟩
  intro L e b m
  exact ⟨fun q => (compactIndex_le _ _ _ _).mpr (q.subset (preimage_mono e)),
    fun w => (u.subset (preimage_mono b)).mono w⟩

end ReducedExceptional

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
