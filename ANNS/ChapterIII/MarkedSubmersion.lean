module

public import ANNS.ChapterIII.MarkedLocalContact
public import ANNS.ChapterIII.LevelIdeal
public import ANNS.ChapterIII.JacobianRows

/-! # ANNS III.2.71–72. From a first-order equation to a submersion in arbitrary dimension -/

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

variable {A B C H₁ : FiniteIdeal R} {D E F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
open AnalyticGeometry.Jacobian
variable {W : Opens Ω} {s : Sections (model Ω).space W}

theorem derivative_direction (hp : p ∈ W)
    (hs : germAt (model Ω) hp s ∈ maximalIdeal (LocalRing (model Ω) p))
    (hn : germAt (model Ω) hp s ∉ maximalIdeal (LocalRing (model Ω) p) ^ 2) :
    ∃ v : H m, fderiv ℂ (Euclidean.extend W s) p.val v ≠ 0 := by
  by_contra! he
  apply hn
  apply (modelFrame p).raise (n := 0) (by rw [pow_one]; exact hs)
  intro j
  rw [pow_one]
  change partialAt p j (germAt (model Ω) hp s) ∈ _
  rw [partial_germ]
  apply ((model Ω).value_eq_zero (U := W) ⟨p,hp⟩ _).mp
  rw [Atlas.value]
  exact he _

theorem derivative_onto (hp : p ∈ W)
    (hs : germAt (model Ω) hp s ∈ maximalIdeal (LocalRing (model Ω) p))
    (hn : germAt (model Ω) hp s ∉ maximalIdeal (LocalRing (model Ω) p) ^ 2) :
    Function.Surjective (fderiv ℂ (tuple (D := Ω) (fun _ : Fin 1 => s)) p.val) := by
  obtain ⟨v,hv⟩ := derivative_direction hp hs hn
  intro y
  refine ⟨(y 0 / fderiv ℂ (Euclidean.extend W s) p.val v) • v,?_⟩
  rw [← rows_eq _ hp,map_smul]
  funext i
  have : i = 0 := Subsingleton.elim _ _
  subst i
  change y 0 / _ * differential p (germAt (model Ω) hp s) v = y 0
  rw [differential_section,div_mul_cancel₀ _ hv]

theorem smooth_level (hp : p ∈ W)
    (hs : germAt (model Ω) hp s ∈ maximalIdeal (LocalRing (model Ω) p))
    (hn : germAt (model Ω) hp s ∉ maximalIdeal (LocalRing (model Ω) p) ^ 2) :
    ∃ k, m = k+1 ∧ Nonempty (Jacobian.Level p (tuple (D := Ω) (fun _ : Fin 1 => s)) k) := by
  let t : Fin 1 → Sections (model Ω).space W := fun _ => s
  have hz : tuple t p.val = 0 := by
    funext i
    change Euclidean.extend W s p.val = 0
    rw [Euclidean.value hp]
    exact ((model Ω).value_eq_zero (U := W) ⟨p,hp⟩ _).mpr hs
  obtain ⟨k,hk,φ,hm,hi,hz',hu,hv,hl⟩ := Slice.submersion_form (analytic_tuple t hp)
    (derivative_onto hp hs hn) hz (Ω.isOpen.mem_nhds p.property)
  exact ⟨k,hk,⟨⟨φ,hm,hi,hz',hu,hv,hl⟩⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
