module

public import ANNS.ChapterIII.DepthClosed

/-! # ANNS III.2.71–72. Each local branch is represented by a unique label through the point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Depth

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

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

open Separation
variable {P Q : SetGerm R x} {c : T ⟶ R} {b : S ⟶ R}

def here (D : ι → Set R.space) (A : Finset ι) (x : R.space) : Finset ι :=
  A.filter fun i => x ∈ D i

theorem mem_here : i ∈ here D A x ↔ i ∈ A ∧ x ∈ D i := Finset.mem_filter

theorem here_subset (D : ι → Set R.space) (A : Finset ι) (x : R.space) :
    here D A x ⊆ A := Finset.filter_subset _ _

theorem label_irreducible (h : Boundary D) (hx : x ∈ D i) :
    Branches.Irreducible R x (setGerm R x (D i)) := by
  obtain ⟨n,t⟩ := (h.one i).1.2 _ hx
  exact t.irreducible h.space (analytic_germ (h.analytic i) x)

theorem under (h : Boundary D) (hs : Branches.Irreducible R x P)
    (he : P ≤ setGerm R x (selected D A)) : ∃ i ∈ here D A x, P ≤ setGerm R x (D i) := by
  obtain ⟨E,rfl⟩ := Branches.representative P
  obtain ⟨i,hi,he⟩ := covered h hs he
  exact ⟨i,mem_here.mpr ⟨hi,(set_le.mp he).self_of_nhds (hs.mem h.space)⟩,he⟩

theorem label_le (hi : i ∈ A) :
    setGerm R x (D i) ≤ setGerm R x (selected D A) :=
  set_le.mpr (Eventually.of_forall fun _ hx => ⟨i,hi,hx⟩)

theorem label_component (h : Boundary D) (hi : i ∈ here D A x) :
    Component R x (setGerm R x (selected D A)) (setGerm R x (D i)) := by
  obtain ⟨ha,hx⟩ := mem_here.mp hi
  refine ⟨label_irreducible h hx,label_le ha,?_⟩
  intro Z hz hs he
  obtain ⟨j,hj,hl⟩ := under h hz hs
  have e : i = j := by_contra fun hn =>
    incomparable h hx (mem_here.mp hj).2 hn (he.trans hl)
  exact e.symm ▸ hl

theorem component_label (h : Boundary D)
    (hp : Component R x (setGerm R x (selected D A)) P) :
    ∃! i, i ∈ here D A x ∧ setGerm R x (D i) = P := by
  obtain ⟨i,hi,he⟩ := under h hp.1 hp.2.1
  have e : setGerm R x (D i) = P := le_antisymm (hp.2.2 _ (label_component h hi).1
    (label_le (mem_here.mp hi).1) he) he
  refine ⟨i,⟨hi,e⟩,?_⟩
  rintro j ⟨hj,ej⟩
  exact by_contra fun hn => incomparable h (mem_here.mp hj).2 (mem_here.mp hi).2 hn
    (ej.trans e.symm).le

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Depth
