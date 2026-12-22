module

public import ANNS.ChapterIII.StableSupport

/-! # ANNS III.2.72. Finite control of the centres implies stationarity -/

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

variable {R : LocRingSpC} {W : Set R.space}

namespace Stages

variable (b : Stages R W)

/-- The finite composite from a later level to an earlier one. -/
def between (n m : ℕ) (h : n ≤ m) : b.level m ⟶ b.level n :=
  Nat.leRecOn (motive := fun k => b.level k ⟶ b.level n) h
    (fun {k} u => b.edge k ≫ u) (𝟙 _)

theorem between_self (n : ℕ) : b.between n n le_rfl = 𝟙 _ :=
  Nat.leRecOn_self _

theorem between_succ {n m : ℕ} (h : n ≤ m) :
    b.between n (m+1) (Nat.le_succ_of_le h) = b.edge m ≫ b.between n m h :=
  Nat.leRecOn_succ h _

theorem between_initial {n m : ℕ} (h : n ≤ m) :
    b.between n m h ≫ b.initial n = b.initial m := by
  induction m,h using Nat.le_induction with
  | base => rw [b.between_self,Category.id_comp]
  | succ m hm ih => rw [b.between_succ hm,Category.assoc,ih,b.next m]

theorem between_comp {n m l : ℕ} (h : n ≤ m) (d : m ≤ l) :
    b.between m l d ≫ b.between n m h = b.between n l (h.trans d) := by
  induction l,d using Nat.le_induction with
  | base => rw [b.between_self,Category.id_comp]
  | succ l hl ih =>
    rw [b.between_succ hl,Category.assoc,ih,b.between_succ (h.trans hl)]

abbrev transition (n k : ℕ) : b.level (n+k) ⟶ b.level n :=
  b.between n (n+k) (Nat.le_add_right n k)

/-- Each subsequent step is a modification over a subset of the
inverse image of B. This includes the step at n and allows empty centres. -/
def Controls (n : ℕ) (B : Set (b.level n).space) : Prop :=
  ∀ k, ∃ Z, Over (b.edge (n+k)) Z ∧ Z ⊆ (b.transition n k).val.base ⁻¹' B

variable {b} {n m : ℕ} {B : Set (b.level n).space}

/-- It suffices to check the actual centres of the blow-ups. -/
theorem Controls.of_stages (h : ∀ k, Over (b.edge (n+k)) ∅ ∨
    ∃ Z, Stage (b.edge (n+k)) Z ∧ Z ⊆ (b.transition n k).val.base ⁻¹' B) :
    b.Controls n B := by
  intro k
  rcases h k with a | ⟨Z,a,hz⟩
  · exact ⟨∅,a,empty_subset _⟩
  exact ⟨Z,a.over,hz⟩

theorem Controls.edge (c : b.Controls n B) (d : n ≤ m) :
    ∃ Z, Over (b.edge m) Z ∧ Z ⊆ (b.between n m d).val.base ⁻¹' B := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le d
  exact c k

theorem Controls.later (c : b.Controls n B) (d : n ≤ m) :
    b.Controls m ((b.between n m d).val.base ⁻¹' B) := by
  intro k
  have hk : m ≤ m+k := Nat.le_add_right _ _
  obtain ⟨Z,hz,hs⟩ := c.edge (d.trans hk)
  rw [← b.between_comp d hk] at hs
  exact ⟨Z,hz,hs⟩

/-- The same exceptional set works for every finite composite. -/
theorem Controls.over (c : b.Controls n B) (ha : AnalyticSubset (b.level n) B)
    (hd : Dense Bᶜ) (d : n ≤ m) : Over (b.between n m d) B := by
  induction m,d using Nat.le_induction with
  | base =>
    rw [b.between_self]
    have a := b.initial_over n
    exact (identity_over a.source a.sourceReduced).enlarge ha hd (empty_subset _)
  | succ m hm ih =>
    obtain ⟨_,a,hz⟩ := c.edge hm
    rw [b.between_succ hm]
    exact a.comp ih ha hd subset_rfl hz

/-- To lift the complement to a later level, invert the finite composite
there. Earlier levels need only the finite transition maps. -/
theorem Controls.settled (c : b.Controls n B) (ha : AnalyticSubset (b.level n) B)
    (hd : Dense Bᶜ) : b.Settled n B := by
  obtain ⟨Z,hz,hs⟩ := c.edge (le_refl n)
  rw [b.between_self] at hs
  have a : Over (b.edge n) B := hz.enlarge ha hd hs
  refine ⟨a,?_⟩
  intro m
  let i := inclusion (b.level n) (outside a.analytic)
  rcases le_total m n with hm | hm
  · exact ⟨i ≫ b.between m n hm,by rw [Category.assoc,b.between_initial hm]⟩
  have hf := c.over ha hd hm
  obtain ⟨e,he⟩ := hf.off
  let j := inclusion (b.level m) (above (b.between n m hm) hf.analytic)
  have hinv : (e.inv ≫ j) ≫ b.between n m hm = i := by
    rw [Category.assoc,show j ≫ b.between n m hm = e.hom ≫ i from he.symm,
      e.inv_hom_id_assoc]
  exact ⟨e.inv ≫ j,by rw [← b.between_initial hm,← Category.assoc,hinv]⟩

variable (b)

/-- Finite centre control over the part of W away from each compact set
implies stationarity without specifying any maps out of a limit. -/
theorem stabilizes_of_centers
    (h : ∀ K : Set R.space, IsCompact K → ∀ᶠ n in atTop,
      ∃ B ⊆ (b.initial n).val.base ⁻¹' (W \ K),
        AnalyticSubset (b.level n) B ∧ b.Controls n B) : b.Stabilizes := by
  intro K hk
  filter_upwards [h K hk] with n hn
  obtain ⟨B,hs,ha,c⟩ := hn
  have hd : Dense Bᶜ := by
    apply (b.initial_over n).dense.mono
    intro p hp hB
    exact hp (hs hB).1
  exact ⟨B,hs,c.settled ha hd⟩

/-- One witnessing level per compact set suffices. Pulling its exceptional
set back along finite transitions supplies every later witness. -/
theorem stabilizes_of_one_stage
    (h : ∀ K : Set R.space, IsCompact K → ∃ n,
      ∃ B ⊆ (b.initial n).val.base ⁻¹' (W \ K),
        AnalyticSubset (b.level n) B ∧ b.Controls n B) : b.Stabilizes := by
  apply b.stabilizes_of_centers
  intro K hk
  obtain ⟨n,B,hs,ha,c⟩ := h K hk
  filter_upwards [eventually_ge_atTop n] with m hm
  refine ⟨_,?_,analytic_preimage ha (b.between n m hm),c.later hm⟩
  rw [← b.between_initial hm]
  intro p hp
  exact hs hp

end Stages

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
