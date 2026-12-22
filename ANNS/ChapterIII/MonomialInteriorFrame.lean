module

public import ANNS.ChapterIII.MonomialInteriorSlots

/-! # ANNS III.2.71–72. A coordinate criterion for permissible centers independent of the presentation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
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

variable [Fintype ι] [hf : LocallyRingedSpace.IsOpenImmersion f.val]

theorem Boundary.frame (b : Boundary D) (hp : f.val.base p₀ = x)
    (u : ∀ᶠ q in 𝓝 p₀, f.val.base q ∈ selected D Finset.univ →
      ∃ j ∈ s₀, q.val j = p₀.val j)
    (e : Fin (k+r) ≃ Fin m)
    (v : ∀ᶠ q in 𝓝 p₀, f.val.base q ∈ Z ↔
      ∀ i : Fin r, q.val (e (Fin.natAdd k i)) = p₀.val (e (Fin.natAdd k i))) :
    Nonempty (CenterAxes D Z x k r) := by
  obtain ⟨s,h⟩ := b.slots hp u
  obtain ⟨B,l,o,hl,hz,he,hv,w⟩ := reframe p₀ e (v.and h)
  let t := l ≫ f
  have hw (q : B) (j : Fin m) :
      (show Ω from l.val.base q).val j = p₀.val j ↔ q.val (e.symm j) = 0 := by
    rw [w]
    simp
  have hZ (q : B) : t.val.base q ∈ Z ↔ Slice.last k r q.val = 0 := by
    refine (hv q).1.trans ?_
    constructor
    · intro a
      funext i
      have u := (hw q _).mp (a i)
      rw [e.symm_apply_apply] at u
      exact u
    intro a i
    apply (hw q _).mpr
    rw [e.symm_apply_apply]
    exact congrFun a i
  refine ⟨⟨⟨_,t,comp_open l f,o,hz,(congrArg f.val.base he).trans hp,hZ⟩,
      s.trans e.symm.toEmbedding,?_⟩⟩
  exact fun i q => ((hv q).2 i).trans (hw q (s i))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
