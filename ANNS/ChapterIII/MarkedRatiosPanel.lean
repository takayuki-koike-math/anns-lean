module

public import ANNS.ChapterIII.MarkedRatiosValues

/-! # ANNS III.2.71–72. The affine coordinate relations of a smooth blowup on both germs and values. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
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

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
open Branches Monomial.Parameters
variable {X₀ : Type} [TopologicalSpace X₀] {M₀ : Atlas X₀} {p₀ : X₀}
    {Ω₀ : Opens (H (n+1))} {o : Ω₀}
    {s₀ t₀ : Fin (n+1) → LocalRing R x}

variable {a₀ : model Ω ⟶ R} {p₁ p₂ : Ω}

variable {O : Type} [CommRing O] [IsLocalRing O] {J₀ : Ideal O} {z₀ : O}
    {U₁ : Set R.space}

open Monomial Adapted
attribute [local instance] Form.immersion Panel.immersion
variable {a : Form R Z x m (n+1)}
    {z : S.space} {f f' : S ⟶ T} {Q₀ : Ideal (LocalRing S z)}

def ratioSlots (c : Panel π y a) : Set (Fin (m+(n+1))) :=
  {i | ∃ j : Fin (n+1), j ≠ c.pivot ∧ Fin.natAdd m j = i}

variable (c : Panel π y a)

theorem panel_system {B : Type} [Mul B] {u v : Fin (m+(n+1)) → B}
    (e : v c.key = u c.key)
    (h : ∀ k : Fin m, v (k.castAdd (n+1)) = u (k.castAdd (n+1)))
    (r : ∀ k : Fin (n+1), k ≠ c.pivot →
      v (Fin.natAdd m k) = u c.key * u (Fin.natAdd m k)) :
    RatioSystem c.key (ratioSlots c) u v := by
  constructor
  · rintro ⟨k,hk,w⟩
    exact hk (Fin.natAdd_injective _ _ w)
  · rintro _ ⟨j,hj,rfl⟩
    exact r j hj
  intro i
  refine Fin.addCases (m := m) (n := n+1) (fun k _ => h k) ?_ i
  intro k hk
  have w : k = c.pivot := by
    by_contra u
    exact hk ⟨k,u,rfl⟩
  subst k
  exact e

theorem panel_values (q : c.dom) : RatioSystem c.key (ratioSlots c)
    q.val (show a.domain from c.down.val.base q).val :=
  panel_system c (c.lead q) (c.fixed q) (c.ratio q)

theorem panel_germs (q : c.dom) : RatioSystem c.key (ratioSlots c)
    (variableGerm q) (Pullback.sharp c.down q ∘ variableGerm (Ω := a.domain)
      (c.down.val.base q)) := by
  have h (i : Fin (m+(n+1))) :
      (Pullback.sharp c.down q ∘ variableGerm (Ω := a.domain) (c.down.val.base q)) i =
        globalGerm (model c.dom) q (pull c.down (coord a.domain i)) := local_global c.down q _
  apply panel_system c
  · rw [h,c.pull_lead]
  · intro k
    rw [h,c.pull_fixed]
  · intro k hk
    rw [h,c.pull_ratio k hk,map_mul,mul_comm]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
