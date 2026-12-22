module

public import ANNS.ChapterIII.MonomialAdaptedPanel

/-! # ANNS III.2.71–72. A discrete center is compatible with every simple normal crossings chart -/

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

theorem Axes.dim_pos (a : Axes D x) (h : Dense Zᶜ) (hx : x ∈ Z) :
    0 < a.dim := by
  by_contra hn
  obtain ⟨_,⟨q,rfl⟩,e⟩ := h.inter_open_nonempty _ (embedding a.map).isOpen_range
    ⟨x,a.p,a.here⟩
  have v : q = a.p := by
    apply Subtype.ext
    funext i
    have := i.isLt
    omega
  rw [v,a.here] at e
  exact e hx

theorem last_only (u : H (0+n)) : Slice.last 0 n u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext j
    by_cases t : ∀ i : Fin n, j ≠ Fin.natAdd 0 i
    · obtain ⟨k,_⟩ := first_block t
      exact Fin.elim0 k
    push Not at t
    obtain ⟨i,rfl⟩ := t
    exact congrFun h i
  rintro rfl
  rfl

theorem Axes.isolated (a : Axes D x) (h : Dense Zᶜ) (hx : x ∈ Z)
    (t : ∀ᶠ y in 𝓝 x, y ∈ Z → y = x) :
    ∃ m n, Nonempty (CenterAxes D Z x m (n+1)) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (a.dim_pos h hx))
  let e : Fin (0+(n+1)) ≃ Fin a.dim := finCongr (by omega)
  have ht : ∀ᶠ q in 𝓝 a.p, a.map.val.base q ∈ Z → a.map.val.base q = x := by
    have p : Tendsto a.map.val.base (𝓝 a.p) (𝓝 x) := by
      rw [show 𝓝 x = 𝓝 (a.map.val.base a.p) from congrArg nhds a.here.symm]
      exact a.map.val.base.hom.continuous.continuousAt
    exact p.eventually t
  obtain ⟨B,f,o,hf,hz,he,v,w⟩ := reframe a.p e ht
  let i := f ≫ a.map
  let _ := comp_open f a.map
  have ho : i.val.base o = x := (congrArg a.map.val.base he).trans a.here
  have u (q : B) : i.val.base q ∈ Z ↔ Slice.last 0 (n+1) q.val = 0 := by
    rw [last_only,← hz]
    constructor
    · intro hq
      have eq : q = o := (embedding i).injective ((v q hq).trans ho.symm)
      exact congrArg Subtype.val eq
    intro hu
    have eq : q = o := Subtype.ext hu
    rwa [eq,ho]
  let s := a.slot.trans e.symm.toEmbedding
  refine ⟨0,n,⟨⟨⟨B,i,comp_open _ _,o,hz,ho,u⟩,s,?_⟩⟩⟩
  intro j q
  refine (a.on j.property (f.val.base q)).trans ?_
  rw [w,a.zero,Pi.zero_apply,add_zero]
  rfl

theorem Boundary.discrete_center (h : Boundary D) (hd : Dense Zᶜ)
    (u : _root_.IsDiscrete Z) : CompatibleCenter D Z := by
  intro x hx
  obtain ⟨V,hV,e⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp u x hx
  obtain ⟨a⟩ := h.charts x
  apply a.isolated hd hx
  filter_upwards [hV.mem_nhds (e.ge (mem_singleton x)).1] with y hy
  exact fun hz => e.le ⟨hy,hz⟩

theorem Boundary.after_discrete [Finite ι] (h : Boundary D) (u : _root_.IsDiscrete Z)
    (d : Stage π Z) : Boundary (after π D Z) :=
  h.adapted (h.discrete_center d.over.downstairs u) d

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
