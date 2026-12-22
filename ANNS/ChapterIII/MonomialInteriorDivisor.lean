module

public import ANNS.ChapterIII.MonomialInteriorSupport

/-! # ANNS III.2.71–72. Changing a smooth component of a crossing divisor into a center. -/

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

theorem Respects.hypersurface (h : Normal R W) (a : Smooth R Z)
    (d : PureCodim R Z 1) (e : Z ⊆ W) : Respects R W Z := by
  intro ι _ D b u x hx
  obtain ⟨c,s,_,w⟩ := h.2 x (e hx)
  have p : c.i.val.base c.center ∈ Z := c.atCenter.symm ▸ hx
  obtain ⟨j,_,t⟩ := hypersurface_slot (s₀ := s) b.manifold a d p (by
    filter_upwards [w] with q hq
    exact fun v => hq.mp (e v))
  let l : Fin 1 ↪ Fin c.dim := ⟨fun _ => j,fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨m,v,f⟩ := end_block l
  refine ⟨m,0,b.frame (s₀ := s) c.atCenter ?_ v ?_⟩
  · filter_upwards [w] with q hq
    exact fun z => hq.mp (u z)
  filter_upwards [t] with q hq
  constructor
  · intro z i
    rw [f]
    exact hq.mp z
  intro z
  have y := z 0
  rw [f] at y
  exact hq.mpr y

theorem Respects.divisor (h : Normal R (W ∪ Z)) (a : Smooth R Z)
    (d : PureCodim R Z 1) : Respects R W Z :=
  fun b t => Respects.hypersurface h a d subset_union_right b (t.trans subset_union_left)

theorem Respects.simple [Fintype ι] (h : Boundary D)
    (v : Respects R (selected D Finset.univ) Z) (b : Stage π Z) :
    Simple T (π.val.base ⁻¹' (selected D Finset.univ ∪ Z)) :=
  h.simple_after (v h Subset.rfl) b

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
