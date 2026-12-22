module

public import ANNS.ChapterIII.LocalBlowAgreement
public import ANNS.ChapterIII.OpenMapLocal

/-! # ANNS III.2.71–72. Lifting maps from reduced spaces by descent from open pieces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 990000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
attribute [local instance] Chart.opened
variable {C D E : Chart W} {P₀ : ι → Chart W}
variable {τ : N ⟶ R} {p q : T ⟶ G} {s : Stabilizing W}

/-- Uniqueness of the lift when the source is reduced and maps to the
complement of W on a dense set. -/
theorem unique_over (a : Over π W) (h : IsComplexSpace T) (r : Reduced T)
    (d : Dense (i.val.base ⁻¹' Wᶜ)) (u : p ≫ π = i) (v : q ≫ π = i) : p = q := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
  let c : Chart W := ⟨R,G,𝟙 _,π,inferInstance,a⟩
  have e : c.map = π := Category.comp_id _
  apply c.unique h r
  · rwa [e,v]
  rw [e,u,v]

theorem lift_local (a : Over π W) (h : IsComplexSpace T) (r : Reduced T)
    (d : Dense (i.val.base ⁻¹' Wᶜ))
    (l : ∀ x : T.space, ∃ (S : LocRingSpC) (j : S ⟶ T) (v : S ⟶ G),
      LocallyRingedSpace.IsOpenImmersion j.val ∧ x ∈ range j.val.base ∧ v ≫ π = j ≫ i) :
    ∃! v : T ⟶ G, v ≫ π = i := by
  let P : ∀ {S : LocRingSpC}, (S ⟶ T) → (S ⟶ G) → Prop :=
    fun {_} j v => v ≫ π = j ≫ i
  have e : ∀ {S L : LocRingSpC} (j : S ⟶ T) (v : S ⟶ G) (b : L ⟶ S),
      LocallyRingedSpace.IsOpenImmersion j.val → LocallyRingedSpace.IsOpenImmersion b.val →
      P j v → P (b ≫ j) (b ≫ v) := by
    intro S L j v b _ _ w
    exact (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) w).trans (Category.assoc _ _ _).symm)
  have g : ∀ {S : LocRingSpC} (j : S ⟶ T) (u v : S ⟶ G),
      LocallyRingedSpace.IsOpenImmersion j.val → P j u → P j v → u = v := by
    intro S j u v hj p q
    exact unique_over (i := j ≫ i) a (space_out j h) (ReducedFunctions.reduced_open j r)
      (d.preimage (embedding j).isOpenMap) p q
  obtain ⟨f,b⟩ := StrictBlowup.Descent.assemble P e g l
  have c : f ≫ π = i := by
    apply StrictBlowup.Descent.hom_ext
    intro x
    obtain ⟨S,j,hj,hx,z⟩ := b x
    exact ⟨S,j,hj,hx,(Category.assoc _ _ _).symm.trans z⟩
  exact ⟨f,c,fun _ v => unique_over a h r d v c⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
