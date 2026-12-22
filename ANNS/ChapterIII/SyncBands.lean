module

public import ANNS.ChapterIII.SyncCutoff

/-! # ANNS III.2.71–72. A common order for layers cut off at different heights -/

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
open Threshold
variable {w : List ι} {z : List σ} {I J : Finset ι} {I₁ J₁ : Finset σ}
    {e : ι → ℕ} {b : σ → ℕ} {μ : Faces ι} {ν : Faces σ}
    {p N₀ : ℕ} {B₀ : σ → Set S.space}
variable {i₀ : ι} {j₀ : σ} {d₁ d₂ : ℕ}

/-- List the first q layers in decreasing order of multiplicity,
preserving the order of the original labels within each layer. -/
def bands (w : List ι) (n : ℕ) : (q : ℕ) → q ≤ n → List (ι × Fin n)
  | 0,_ => []
  | q+1,h => w.map (fun i => (i,⟨q,h⟩)) ++ bands w n q (Nat.le_of_succ_le h)

theorem mem_bands {j : Fin n} (q : ℕ) (h : q ≤ n) :
    (i₀,j) ∈ bands w n q h ↔ i₀ ∈ w ∧ j.val < q := by
  induction q with
  | zero => simp [bands]
  | succ q ih =>
    rw [bands,List.mem_append,ih]
    constructor
    · rintro (u|⟨t,f⟩)
      · obtain ⟨i,k,g⟩ := List.mem_map.mp u
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
        exact ⟨k,Nat.lt_succ_self _⟩
      exact ⟨t,Nat.lt_succ_of_lt f⟩
    rintro ⟨t,f⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ f) with r|r
    · exact .inl (List.mem_map.mpr ⟨_,t,Prod.ext rfl (Fin.ext r.symm)⟩)
    exact .inr ⟨t,r⟩

theorem nodup_bands (d : w.Nodup) (q : ℕ) (h : q ≤ n) : (bands w n q h).Nodup := by
  induction q with
  | zero => exact List.nodup_nil
  | succ q ih =>
    rw [bands,List.nodup_append]
    refine ⟨d.map (fun _ _ e => congrArg Prod.fst e),ih _,?_⟩
    intro i hi j hj e
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hi
    subst j
    exact (Nat.lt_irrefl q) ((mem_bands q _).mp hj).2

def block (w : List ι) (n : ℕ) : List (ι × Fin n) := bands w n n le_rfl

theorem Listing.block_of (d : Listing w) (n : ℕ) : Listing (block w n) := by
  refine ⟨nodup_bands d.nodup n le_rfl,?_⟩
  rintro ⟨i,j⟩
  exact (mem_bands _ _).mpr ⟨d.full i,j.isLt⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
