module

public import ANNSUedaBridge.FormalTensorIntersections

/-! # ANNS IV.2.19. A common interval of orders for all points of a small Stein open -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

namespace Division
open Oka.Grauert Oka.Stein
variable {I K T : Type} [Fintype I] [Fintype K] [Fintype T]

/-- Uniform control of the topology induced on the relations. No
Noetherianity of the ring of sections on the open is needed. -/
def Controlled (J : DefiningIdeal R) (s : I → Coherence.Sec M B) : Prop :=
  ∃ m : ℕ → ℕ, (∀ n, n ≤ m n) ∧ (∀ n, m n ≤ m (n+1)) ∧
    ∀ n y (b : y ∈ B), Induces (J.atPoint y) (LinearMap.ker (equation b s)) (m n) n

theorem order_compact (h : IsComplexSpace R) (hm : Coherent M) (e : Framed J B)
    {s : I → Coherence.Sec M B} {r : K → I → Fun R B} (g : Presents s r)
    {F : Set R.space} (k : IsCompact F) (i : F ⊆ B) (n : ℕ) :
    ∃ m, n ≤ m ∧ ∀ y (a : y ∈ F), Induces (J.atPoint y) (LinearMap.ker (equation (i a) s)) m n := by
  let D (m : ℕ) := {y : R.space | ∀ v : y ∈ B,
    Induces (J.atPoint y) (LinearMap.ker (equation v s)) m n}
  have d : Monotone D := fun _ _ l _ t v => (t v).mono l
  have t : F ⊆ ⋃ m, interior (D m) := by
    intro x a
    obtain ⟨m,_,c⟩ := induces_near h hm e g (i a) n
    exact mem_iUnion.mpr ⟨m,mem_interior_iff_mem_nhds.mpr c⟩
  obtain ⟨l,w⟩ := k.elim_directed_cover (fun m => interior (D m)) (fun _ => isOpen_interior) t
    (directed_of_isDirected_le fun _ _ a => interior_mono (d a))
  exact ⟨max n l,le_max_left _ _,fun _ a => d (le_max_right _ _) (interior_subset (w a)) (i a)⟩

theorem controlled_inside (h : IsComplexSpace R) (hm : Coherent M) (e : Framed J B)
    {s : I → Coherence.Sec M B} {r : K → I → Fun R B} (g : Presents s r)
    (b : x ∈ B) : ∃ (A : Opens R.space) (j : A ≤ B), x ∈ A ∧
      SteinOpen (ThickModel.functions h) A ∧ Controlled J (cutRow j s) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  obtain ⟨F,k,v,i⟩ := exists_compact_subset B.isOpen b
  obtain ⟨A,j,a,u⟩ := ThickModel.atlas h x (⟨interior F,isOpen_interior⟩ : Opens R.space) v
  have l : (A : Set R.space) ⊆ F := fun _ q => interior_subset (j q)
  have w : A ≤ B := l.trans i
  choose t c d using order_compact h hm e g k i
  let m : ℕ → ℕ := Nat.rec (t 0) (fun n y => max y (t (n+1)))
  have z (n : ℕ) : t n ≤ m n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  refine ⟨A,w,a,u,m,fun n => (c n).trans (z n),fun n => le_max_left _ _,?_⟩
  intro n y a
  rw [equation_cut]
  exact (d n y (l a)).mono (z n)


end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
