module

public import ANNS.ChapterIII.StableSchedule

/-! # ANNS III.2.72. Constructing a modification from stabilizing stages -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings IdentityGluing
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Schedule

/-- A complex space with a fixed structural map. Intermediate spaces
carry neither a chosen embedding nor an assumed map from a resolution. -/
structure Position (R : LocRingSpC) where
  obj : LocRingSpC
  proj : obj ⟶ R
  complex : IsComplexSpace obj
  reduced : Reduced obj

namespace Position

def Move (A : Set R.space) (x y : Position R) : Prop :=
  ∃ g : y.obj ⟶ x.obj, y.proj = g ≫ x.proj ∧ (Over g ∅ ∨
    ∃ Z, Stage g Z ∧ Z ⊆ x.proj.val.base ⁻¹' A)

theorem move_self (A : Set R.space) (x : Position R) : Move A x x :=
  ⟨𝟙 _,(Category.id_comp _).symm,Or.inl (identity_over x.complex x.reduced)⟩

def Nice (x : Position R) (W K : Set R.space) : Prop :=
  ∃ V : Opens R.space, K ⊆ (V : Set R.space) ∧
    Crossings.Simple (x.obj.restrict (preOpen x.proj V))
      ((inclusion x.obj (preOpen x.proj V) ≫ x.proj).val.base ⁻¹' W)

def Finite (x : Position R) (W : Set R.space) : Prop := ∃ k, Steps x.proj W k

theorem steps_source {Y X : LocRingSpC} {f : Y ⟶ X} {A : Set X.space} {k : ℕ}
    (a : Steps f A k) : IsComplexSpace Y ∧ Reduced Y := by
  induction a with
  | iso h => exact ⟨h.source,h.sourceReduced⟩
  | single h _ => exact ⟨h.over.source,h.over.sourceReduced⟩
  | comp _ _ _ ih => exact ih

/-- Split an arbitrarily parenthesized finite sequence into individual
edges, keeping the exclusion of the protected subset at each step. -/
theorem steps_segment {Y X : LocRingSpC} {f : Y ⟶ X} {A : Set X.space} {k : ℕ}
    (a : Steps f A k) (p : X ⟶ R) (hc : IsComplexSpace X) (hr : Reduced X)
    (h : A ⊆ p.val.base ⁻¹' W) :
    ∃ m, Segment (Move W) ⟨X,p,hc,hr⟩
      ⟨Y,f ≫ p,(steps_source a).1,(steps_source a).2⟩ m := by
  induction a with
  | iso u => exact ⟨1,.cons ⟨_,rfl,Or.inl u⟩ (.nil _)⟩
  | single b hz => exact ⟨1,.cons ⟨_,rfl,Or.inr ⟨_,b,hz.trans h⟩⟩ (.nil _)⟩
  | @comp X Y Z f g A k l a b i j =>
    obtain ⟨m,u⟩ := i p hc hr h
    obtain ⟨n,v⟩ := j (f ≫ p) (steps_source a).1 (steps_source a).2 (preimage_mono h)
    rw [Category.assoc]
    exact ⟨_,u.join v⟩

end Position

end Schedule


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
