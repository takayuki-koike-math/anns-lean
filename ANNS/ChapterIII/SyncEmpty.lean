module

public import ANNS.ChapterIII.SyncAnyOrder
public import ANNS.ChapterIII.IsolatedDimension

/-! # ANNS III.2.71–72. The empty cosupport case and dimension zero -/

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
variable {R S T L G N Q P : LocRingSpC} {n m k d l : ℕ} {ι σ : Type}
variable {π : T ⟶ R} {ρ : L ⟶ S} {τ : N ⟶ T} {θ : Q ⟶ L}
variable {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ T} {g : G ⟶ L} {q : P ⟶ G}
variable {Z K U : Set R.space} {W E V : Set S.space} {X : Set T.space} {Y : Set L.space}
variable {A M : FiniteIdeal R} {B H₁ : FiniteIdeal S} {C : FiniteIdeal T} {D : FiniteIdeal L}
variable {r : Route π k} {s : Route ρ l} {t : Route τ d} {u : Route θ m}
variable {F : ι → Set R.space} {H : ι → Set S.space}
variable {a : Pairs R S}
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {γ : List (Set T.space)} {δ : List (Set L.space)}
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {y : IsComplexManifold S}
variable {P₁ P₂ : Method}
variable {A₁ M₁ : FiniteIdeal T} {B₁ H₂ : FiniteIdeal L}
    {A₂ : FiniteIdeal R} {B₂ : FiniteIdeal S} {d₁ d₂ : ℕ} {δ₀ : Dimension.Value}
open Dimension
open scoped ENat

namespace Method

theorem Run.off (x : P₁.Run α A n r) (z : P₂.Run β B n s) (p : Mutual a)
    (v : a.Fixed (locus A.ideal n) ∅) (w : a.Fixed ∅ (locus B.ideal n)) :
    Together a r s := by
  have t := x.detached p.forward v
  have f : (a.left π).Fixed ∅ (locus B.ideal n) := w.left p.forward π
  exact .apart t (z.detached (p.left t).backward f.flip)

theorem Run.no_locus (x : P₁.Run α A n r) (z : P₂.Run β B n s) (p : Mutual a)
    (v : a.Keeps A B) (u : locus A.ideal n = ∅) : Together a r s := by
  have k : a.Fixed ∅ (locus B.ideal n) := by rw [← u]; exact v.order n
  apply x.off z p _ k
  rw [u]
  intro G i j _ _ _
  rfl

def empty : Method where
  accepts _ A n _ := locus A.ideal n = ∅

theorem empty_agrees (P₁ : Method) : empty.Agrees P₁ := by
  constructor
  intro R S T L π ρ k l n α β A B r s a x y _ p w _
  exact x.no_locus y p w x.rule

theorem empty_solves (Γ : Comparisons R) (h : IsComplexManifold R) (α : List (Set R.space))
    (K : Set R.space) (v : locus A.ideal n = ∅) : empty.Solves Γ h α A n K :=
  ⟨R,𝟙 R,0,idle R,⟨h,idle_ends v,v⟩,History.idle_route ..⟩

theorem at_zero : empty.AtMax 0 := by
  constructor
  intro R Γ α A K n _ z _ hd _ hn t
  have v : Dense (locus A.ideal n)ᶜ := (t.dense z.manifold A.finite).mono
    (compl_subset_compl.mpr ((locus_anti A.ideal hn).trans (locus_one _).le))
  apply empty_solves
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have o := (zero_iff_isolated (example_2_31_i z.manifold) x).mp
    (le_antisymm (hd x) (nonneg R x))
  obtain ⟨y,rfl,g⟩ := mem_closure_iff.mp (v x) _ o (mem_singleton x)
  exact g hx

end Method

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
