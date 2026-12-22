module

public import ANNS.ChapterIII.MonomialInteriorPlanes

/-! # ANNS III.2.71–72. Recovering and reindexing distinct boundary labels through a point. -/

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

theorem Boundary.slots (b : Boundary D) (hp : f.val.base p₀ = x)
    (u : ∀ᶠ q in 𝓝 p₀, f.val.base q ∈ selected D Finset.univ →
      ∃ j ∈ s₀, q.val j = p₀.val j) :
    ∃ s : through D x ↪ Fin m,
      ∀ᶠ q in 𝓝 p₀, ∀ i : through D x, f.val.base q ∈ D i.val ↔ q.val (s i) = p₀.val (s i) := by
  have v (i : through D x) :
      ∃ j ∈ s₀, ∀ᶠ q in 𝓝 p₀, f.val.base q ∈ D i.val ↔ q.val j = p₀.val j := by
    apply hypersurface_slot b.manifold (b.one i.val).1 (b.one i.val).2
    · rw [hp]; exact i.property
    filter_upwards [u] with q hq
    exact fun e => hq ⟨i.val,Finset.mem_univ _,e⟩
  choose j _ e using v
  have inj : Function.Injective j := by
    intro i k he
    apply b.different
    have hh : Filter.map f.val.base (𝓝 (show (model Ω).space from p₀)) = 𝓝 x :=
      (hf.base_open.map_nhds_eq p₀).trans (congrArg nhds hp)
    rw [← hh,eventually_map]
    filter_upwards [e i,e k] with q hi hk
    rw [hi,hk,he]
    exact id
  exact ⟨⟨j,inj⟩,eventually_all.mpr e⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
