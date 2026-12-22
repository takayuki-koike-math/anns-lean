module

public import ANNS.ChapterIII.MonomialInteriorFrame

/-! # ANNS III.2.71–72. Changing boundary labels without losing admissibility of a center. -/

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

/-- Every finite collection of normal crossing labels supported in W is compatible with Z. -/
def Respects (R : LocRingSpC) (W Z : Set R.space) : Prop :=
  ∀ {ι : Type} [Fintype ι] {D : ι → Set R.space}, Boundary D →
    selected D Finset.univ ⊆ W → CompatibleCenter D Z

theorem Respects.discrete (h : Dense Zᶜ) (v : _root_.IsDiscrete Z) : Respects R W Z :=
  fun b _ => b.discrete_center h v

theorem Respects.mono {W' : Set R.space} (h : Respects R W Z)
    (v : W' ⊆ W) : Respects R W' Z := fun b e => h b (e.trans v)

variable [Fintype ι]

theorem CenterAxes.covers (h : Boundary D) (c : CenterAxes D Z x m r) :
    ∀ᶠ q in 𝓝 c.chart.center, c.chart.map.val.base q ∈ selected D Finset.univ →
      ∃ j ∈ (Finset.univ : Finset (Fin (m+r))), q.val j = c.chart.center.val j := by
  have t (i : ι) : ∀ᶠ q in 𝓝 c.chart.center, c.chart.map.val.base q ∈ D i → x ∈ D i := by
    by_cases h' : x ∈ D i
    · exact .of_forall fun _ _ => h'
    have ho := (h.closed i).isOpen_compl.preimage c.chart.map.val.base.hom.continuous
    have a : c.chart.center ∈ c.chart.map.val.base ⁻¹' (D i)ᶜ := by
      change c.chart.map.val.base c.chart.center ∉ D i
      rwa [c.chart.here]
    filter_upwards [ho.mem_nhds a] with q hq
    exact fun u => (hq u).elim
  filter_upwards [eventually_all.mpr t] with q hq
  rintro ⟨i,_,hi⟩
  let j : through D x := ⟨i,hq i hi⟩
  exact ⟨c.slot j,Finset.mem_univ _,((c.plane j q).mp hi).trans (congrFun c.chart.zero _).symm⟩

theorem Boundary.respects (h : Boundary D) (z : CompatibleCenter D Z) :
    Respects R (selected D Finset.univ) Z := by
  intro σ _ E b w x hx
  obtain ⟨m,n,⟨c⟩⟩ := z x hx
  refine ⟨m,n,b.frame (s₀ := Finset.univ) c.chart.here ?_ (Equiv.refl _) ?_⟩
  · filter_upwards [c.covers h] with q hq
    exact fun a => hq (w a)
  apply Eventually.of_forall
  intro q
  rw [c.chart.equation,c.chart.zero]
  exact ⟨fun eq j => congrFun eq j,fun u => funext u⟩

theorem Boundary.respects_stratum (h : Boundary D) (e : C.Nonempty) :
    Respects R (selected D Finset.univ) (stratum D C) :=
  h.respects (h.stratum_center e)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
