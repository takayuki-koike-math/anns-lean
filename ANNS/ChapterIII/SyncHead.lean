module

public import ANNS.ChapterIII.SyncContactRun

/-! # ANNS III.2.71–72. Separating the first boundary label without losing the order of the others -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R S T L P Q U V N O X Y G J : LocRingSpC} {n m k l d e : ℕ}
variable {π : T ⟶ R} {ρ : L ⟶ S} {φ : U ⟶ P} {ψ : V ⟶ Q}
variable {τ : N ⟶ T} {θ : O ⟶ L} {ξ : X ⟶ U} {η : Y ⟶ V}
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space} {H : Set Q.space}
variable {r : Route π k} {s : Route ρ l} {t : Route φ d} {u : Route ψ m}
variable {a : Pairs R S} {b : Pairs P Q}
variable {M A C : FiniteIdeal R} {B D H₁ : FiniteIdeal S}
    {M₁ A₁ C₁ : FiniteIdeal T} {B₁ D₁ H₂ : FiniteIdeal L}
    {i : G ⟶ R} {j : G ⟶ S} {l₁ : J ⟶ M.ideal.object} {l₂ : J ⟶ H₁.ideal.object}
    {f : M.ideal.object ⟶ P} {g : H₁.ideal.object ⟶ Q}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S}
variable {x : SliceData R P} {y : SliceData S Q}
    {x₁ : SliceData T U} {y₁ : SliceData L V}
attribute [local instance] SliceData.immersion
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : σ → Set S.space}
    {Γ : Comparisons R} {Δ : Comparisons S} {P₁ P₂ : Method}
open Nat (factorial factorial_pos)
open Dimension
open scoped ENat
variable {w : List ι} {z₀ : List σ} {γ : List (Set R.space)} {δ : List (Set S.space)}
    {Z₀ : Set R.space} {W₀ : Set S.space} {M₀ C₀ : FiniteIdeal R} {H₀ D₀ : FiniteIdeal S}
variable {Y₁ Y₂ : Set R.space} {X₀ X₁ : Set S.space}
    {r₁ : Route τ l} {s₁ : Route θ m}
    {α₁ : List (Set T.space)} {β₁ : List (Set L.space)}

theorem Listing.permute {w' : List ι} (u : Listing w) (p : w.Perm w') : Listing w' :=
  ⟨p.nodup_iff.mp u.nodup,fun i => p.mem_iff.mp (u.full i)⟩

def insertHead (i : ι) (w : List ι) (h : i ∉ w) : Option {x // x ∈ w} ↪ ι where
  toFun := fun j => match j with
    | none => i
    | some k => k.val
  inj' := by
    rintro (_|a) (_|b) e
    · rfl
    · exact (h ((show i = b.val from e).symm ▸ b.property)).elim
    · exact (h ((show a.val = i from e) ▸ a.property)).elim
    · exact congrArg some (Subtype.ext e)

namespace OrderedBoundary

theorem swap (u : OrderedBoundary Γ (α ++ γ)) : OrderedBoundary Γ (γ ++ α) := by
  obtain ⟨ι,t,F,v,d,l,y,e⟩ := u
  obtain ⟨a,b,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp e
  exact ⟨ι,t,F,b ++ a,d,l,y.permute List.perm_append_comm,List.map_append⟩

theorem split (u : OrderedBoundary Γ (Z :: α)) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Set R.space) (w : List ι),
      Boundary (augmented Z F) ∧ Γ.Fixed Z ∧ Γ.Labels F ∧ Listing w ∧ w.map F = α := by
  obtain ⟨ι,t,F,v,d,l,y,e⟩ := u
  obtain ⟨i,a,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp e
  obtain ⟨h,p⟩ := List.nodup_cons.mp y.nodup
  let G : {x // x ∈ a} → Set R.space := fun j => F j.val
  have f : augmented (F i) G = F ∘ insertHead i a h := by
    funext j
    cases j <;> rfl
  exact ⟨_,inferInstance,G,a.attach,f.symm ▸ d.reindex (insertHead i a h),
    l i,fun j => l j.val,⟨p.attach,List.mem_attach _⟩,List.attach_map_val⟩

end OrderedBoundary

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
