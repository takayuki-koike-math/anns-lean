module

public import ANNS.ChapterIII.DiskExtensionGermSets

/-! # ANNS III.2.88. Finite projections with a possibly ramified central fibre. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open Parametrization Oka.FiniteMap

structure Piece (n : ℕ) where
  dim : ℕ
  q : ℕ
  Z : Set (H n)
  π : H n → H dim
  D : Set (H dim)
  d : H dim → ℂ
  data : ProjectionData π Z D d
  pos : 0 < q
  degree : ∀ y ∈ away D d, (Points π Z y).ncard = q

namespace Piece

variable (P : Piece n)

abbrev Base := H P.dim

def regular := away P.D P.d

abbrev fiber (y : P.Base) := Points P.π P.Z y

structure Single (x : H n) : Prop where
  mem : x ∈ P.Z
  base : P.π x ∈ P.D
  unique : ∀ a ∈ P.fiber (P.π x), a = x

theorem regular_open : IsOpen P.regular := away_open P.data.base P.data.analytic

theorem dense (y : P.Base) (hy : y ∈ P.D) :
    ∃ᶠ z in 𝓝 y, z ∈ P.regular := by
  obtain ⟨a,ha,rfl⟩ := P.data.onto hy
  intro h
  have hc := ((P.data.finite _ hy).hol a ⟨ha,rfl⟩).continuousAt
  obtain ⟨w,hw,hD,hn⟩ := ((P.data.dense _ hy a ⟨ha,rfl⟩).and_eventually
    (hc.eventually ((P.data.base.eventually_mem hy).and h))).exists
  exact hn ⟨hD,hw.2⟩

variable {P}

theorem Single.only (hx : P.Single x) : P.fiber (P.π x) = {x} :=
  Set.ext fun z => ⟨fun h => hx.unique z h,by rintro rfl; exact ⟨hx.mem,rfl⟩⟩

theorem Single.analytic (hx : P.Single x) : AnalyticSetAt P.Z x :=
  (P.data.finite _ hx.base).space _ ⟨hx.mem,rfl⟩

theorem Single.projection (hx : P.Single x) : AnalyticAt ℂ P.π x :=
  (P.data.finite _ hx.base).hol _ ⟨hx.mem,rfl⟩

theorem Single.small (hx : P.Single x) {R : H n → Prop} (h : ∀ᶠ z in 𝓝 x, R z) :
    ∀ᶠ y in 𝓝 (P.π x), ∀ z ∈ P.fiber y, R z :=
  (P.data.finite _ hx.base).closed fun z hz => (hx.unique z hz).symm ▸ h

variable (P)

def nodes (y : P.Base) : Finset (H n) :=
  if hy : y ∈ P.D then (P.data.finite y hy).finite.toFinset else ∅

variable {P} {y : P.Base}

theorem mem_nodes (hy : y ∈ P.D) (z : H n) : z ∈ P.nodes y ↔ z ∈ P.fiber y := by
  rw [nodes,dite_eq_left hy,Set.Finite.mem_toFinset]

theorem card_nodes (hy : y ∈ P.regular) : (P.nodes y).card = P.q := by
  rw [nodes,dite_eq_left hy.1,← Set.ncard_eq_toFinset_card _ (P.data.finite y hy.1).finite]
  exact P.degree y hy

theorem enumerate (hy : y ∈ P.regular) :
    ∃ f : Fin P.q → H n, Injective f ∧ ∀ i, f i ∈ P.fiber y := by
  let e := (P.nodes y).equivFinOfCardEq (card_nodes hy)
  refine ⟨fun i => (e.symm i).val,Subtype.val_injective.comp e.symm.injective,?_⟩
  exact fun i => (mem_nodes hy.1 _).mp (e.symm i).property

theorem listing (hy : y ∈ P.regular) {s : Fin P.q → H n}
    (hs : Injective s) (hm : ∀ i, s i ∈ P.fiber y) :
    range s = P.fiber y := by
  apply Set.eq_of_subset_of_ncard_le (range_subset_iff.mpr hm) _ (P.data.finite y hy.1).finite
  rw [P.degree _ hy,Set.ncard_range_of_injective hs,Nat.card_fin]

def trace (P : Piece n) (u : H n → ℝ) (y : P.Base) := ∑ z ∈ P.nodes y, u z

theorem trace_of_list (hy : y ∈ P.regular) {s : Fin P.q → H n}
    (hs : Injective s) (hm : ∀ i, s i ∈ P.fiber y) :
    P.trace u y = ∑ i, u (s i) := by
  symm
  apply Finset.sum_bij (fun i _ => s i)
  · exact fun i _ => (mem_nodes hy.1 _).mpr (hm i)
  · exact fun _ _ _ _ h => hs h
  · intro z hz
    obtain ⟨i,hi⟩ := (listing hy hs hm).ge ((mem_nodes hy.1 _).mp hz)
    exact ⟨i,Finset.mem_univ _,hi⟩
  exact fun _ _ => rfl

end Piece

end ANNS.ChapterIII.DiskExtension

