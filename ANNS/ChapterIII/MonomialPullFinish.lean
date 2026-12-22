module

public import ANNS.ChapterIII.MonomialPullPrincipal

/-! # ANNS III.2.71–72. SNC support and invertibility as soon as all local minima exist -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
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
variable {W : Set R.space} (c : Panel π y a)

open Along
variable {i j : Fin m} {A B : Set R.space}

variable {i₀ : ι} {u : ι → ℕ} {w : σ → ι → ℕ}

variable [Fintype ι]

omit [Fintype ι] in
theorem Boundary.dense_union (h : Boundary D) (C : Finset ι) :
    Dense (selected D C)ᶜ := by
  induction C using Finset.induction_on with
  | empty =>
    have e : selected D ∅ = ∅ := by ext; simp [selected]
    rw [e,compl_empty]
    exact dense_univ
  | @insert i C _ ih =>
    have he : stratum D {i} = D i := by ext; simp [stratum]
    have hd := h.dense (Finset.singleton_nonempty i)
    rw [he] at hd
    rw [select_insert,compl_union]
    apply dense_iff_inter_open.mpr
    intro V hv hn
    obtain ⟨x,⟨hx,hi⟩,hs⟩ := ih.inter_open_nonempty _
      (hv.inter (h.closed i).isOpen_compl) (hd.inter_open_nonempty _ hv hn)
    exact ⟨x,hx,hi,hs⟩

theorem Presented.dense [Nonempty σ] (e : Presented I D w) (h : Boundary D) :
    Dense I.supportᶜ := by
  apply (h.dense_union Finset.univ).mono
  intro z hz hp
  obtain ⟨i,hi,_⟩ := (e.support h z).mp hp (Classical.arbitrary σ)
  exact hz ⟨i,Finset.mem_univ _,hi⟩

def commonLabels (w : σ → ι → ℕ) : Finset ι := Finset.univ.filter (Common w)

theorem Presented.support_eq (e : Presented I D w) (h : Boundary D)
    (hm : Principal (faces D) w) : I.support = selected D (commonLabels w) := by
  ext p
  rw [e.support h p]
  constructor
  · intro hp
    obtain ⟨t,ht⟩ := hm _ ⟨p,rfl⟩
    obtain ⟨i,hi,hu⟩ := hp t
    have hs : Common w i := fun s => hu.trans_le (ht s i hi)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,hi⟩
  rintro ⟨i,hi,hp⟩ t
  exact ⟨i,hp,(Finset.mem_filter.mp hi).2 t⟩

theorem Presented.finish [Nonempty σ] (e : Presented I D w) (h : Boundary D)
    (hf : LocallyFinitelyGenerated I.asModule) (hm : Principal (faces D) w) :
    Modules.Invertible I.asModule ∧ Simple R I.support := by
  refine ⟨invertible_of_principal_stalks h.manifold hf (e.dense h) (e.principal h hm),?_⟩
  rw [e.support_eq h hm]
  exact h.simple _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
