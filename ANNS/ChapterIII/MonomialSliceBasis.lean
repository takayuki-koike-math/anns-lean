module

public import ANNS.ChapterIII.MonomialSliceDelete

/-! # ANNS III.2.71–72. Quotienting a coordinate system by one distinguished label. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

attribute [local instance] Panel.immersion
variable {W : Set R.space} {i : ι} {k : ℕ}

open Marked Marked.Divisorial
variable {E : σ → Set R.space} {p₀ : Ω} {s₀ : Finset (Fin m)}
    {f : model Ω ⟶ R}
attribute [local instance] Patch.immersion

variable {j : model Ω ⟶ R} {d : ℕ}

variable {M N : FiniteIdeal R} {P : FiniteIdeal T}
    {q : M.ideal.base} {j₀ : ι}

theorem LocalBasis.section_basis (b : Boundary (augmented M.ideal.support D))
    (w : SimpleEquation M) (q : M.ideal.base)
    (t : LocalBasis (augmented M.ideal.support D) q.val (n+1)) :
    Nonempty (LocalBasis (inverse M.ideal.inclusionMap D) q n) := by
  let := M.ideal.local_stalk q
  let f := M.ideal.germRestrict q
  let h := head D (show q.val ∈ M.ideal.support from q.property)
  let i := t.slot h
  let j := keep M.ideal.support D q.val
  have e : f (t.param i) = 0 := by
    change t.param i ∈ RingHom.ker (M.ideal.germRestrict q)
    rw [M.ideal.germRestrict_ker]
    have v : M.ideal.atPoint q.val = Ideal.span {t.param i} :=
      (w.divisor_at b.manifold q.property).2.symm.trans (t.equation h)
    rw [v]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨l,hl⟩ := omit_position (j.trans t.slot) i
    (fun u eq => keep_ne D q.property u (t.slot.injective eq))
  refine ⟨⟨w.dim b.manifold q t.dim,fun k => f (t.param (i.succAbove k)),
    omit_generator f (M.ideal.germRestrict_surjective q) t.param t.gen i e,l,?_⟩⟩
  intro a
  let z : through D q.val := a
  have v : (vanishing R (D z.val)).atPoint q.val = Ideal.span {t.param (t.slot (j z))} :=
    t.equation (j z)
  rw [b.slice_at w]
  change Ideal.map f ((vanishing R (D z.val)).atPoint q.val) =
    Ideal.span {f (t.param (i.succAbove (l z)))}
  rw [v,hl,Ideal.map_span,Set.image_singleton]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
