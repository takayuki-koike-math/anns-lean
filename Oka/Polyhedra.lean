module

public import Oka.GlobalCoordinates

/-! Analytic polyhedra. A finite family of global functions embeds a neighbourhood
of an arbitrary compact subset as a closed analytic subset of an open polydisc. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J : Type} {p : X}
variable {A : Functions X}


/-- The outer polyhedron is cut inside a compact set B with the outer inequalities
excluding its boundary. The inner polydisc leaves room for taking germs. -/
structure Piece (A : Functions X) where
  I : Type
  finite : Fintype I
  s : I → A.Global
  r : I → ℝ
  R : I → ℝ
  room : ∀ i, r i < R i
  B : Set X
  compact : IsCompact B
  ready : Ready s B
  away : ∀ x ∈ B, (∀ i, ‖A.val (s i) x‖ < R i) → x ∈ interior B

namespace Piece

variable (P : Piece A)
instance : Fintype P.I := P.finite

abbrev V := P.I → ℂ
abbrev D := polydisc (0 : P.V) P.R
abbrev G := polydisc (0 : P.V) P.r
abbrev K := closedPoly (ContinuousLinearEquiv.refl ℂ P.V) 0 P.r
abbrev f := A.tuple P.s
abbrev frame := axes (ContinuousLinearEquiv.refl ℂ P.V)

theorem continuous : Continuous P.f := A.tuple_cont P.s
theorem brick : Brick P.frame P.K := closedPoly_brick _ _ _
theorem small : (P.G : Set P.V) ⊆ P.K := fun _ h i => Metric.ball_subset_closedBall (h i)
theorem room' : P.K ⊆ P.D := fun _ h i => (Metric.mem_ball.mpr
  (lt_of_le_of_lt (Metric.mem_closedBall.mp (h i)) (P.room i)))

def cut (U : Opens P.V) : Opens X :=
  ⟨interior P.B ∩ P.f ⁻¹' U,isOpen_interior.inter (U.isOpen.preimage P.continuous)⟩

abbrev outer := P.cut P.D
abbrev inner := P.cut P.G

theorem outer_iff (x : X) : x ∈ P.outer ↔ x ∈ P.B ∧ P.f x ∈ P.D := by
  constructor
  · exact fun h => ⟨interior_subset h.1,h.2⟩
  · exact fun h => ⟨P.away x h.1 (fun i => by
      simpa only [Metric.mem_ball,Pi.zero_apply,dist_zero_right] using! h.2 i),h.2⟩

theorem inner_le : P.inner ≤ P.outer := fun _ hx => ⟨hx.1,P.room' (P.small hx.2)⟩
theorem to_B : (P.outer : Set X) ⊆ P.B := fun _ hx => interior_subset hx.1
theorem inj : InjOn P.f P.outer := P.ready.1.mono P.to_B
theorem cover (x : X) (hx : x ∈ P.outer) : ∃ U : Opens X, x ∈ U ∧ A.Coordinates P.s U :=
  P.ready.2 _ (P.to_B hx)

end Piece

theorem barrier {K B : Set X} (hb : IsCompact B)
    (hi : A.hull K ⊆ interior B) :
    ∃ (I : Type) (_ : Fintype I) (s : I → A.Global) (r R : I → ℝ),
      (∀ i, r i < R i) ∧ (∀ x ∈ K, ∀ i, ‖A.val (s i) x‖ < r i) ∧
      ∀ x ∈ B, (∀ i, ‖A.val (s i) x‖ < R i) → x ∈ interior B := by
  let C := B \ interior B
  have ha (p : C) : ∃ (s : A.Global) (r R : ℝ), r < R ∧
      (∀ x ∈ K, ‖A.val s x‖ < r) ∧ R < ‖A.val s p‖ := by
    have hn : p.val ∉ A.hull K := fun h => p.property.2 (hi h)
    unfold Functions.hull at hn
    simp only [mem_ofPred_eq] at hn
    push Not at hn
    obtain ⟨s,b,hs,he⟩ := hn
    obtain ⟨r,hbr,hr⟩ := exists_between he
    obtain ⟨R,hrR,hR⟩ := exists_between hr
    exact ⟨s,r,R,hrR,fun x hx => (hs x hx).trans_lt hbr,hR⟩
  choose s r R hr hk he using ha
  obtain ⟨T,ht⟩ := (hb.diff isOpen_interior).elim_finite_subcover
    (fun p => {x | R p < ‖A.val (s p) x‖})
    (fun p => isOpen_lt continuous_const (A.continuous _).norm)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,he ⟨x,hx⟩⟩)
  refine ⟨T,inferInstance,fun i => s i.val,fun i => r i.val,fun i => R i.val,
    fun i => hr _,fun x hx i => hk _ x hx,?_⟩
  intro x hx h
  by_contra hn
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (ht (show x ∈ C from ⟨hx,hn⟩))
  exact (h ⟨i,hi⟩).not_ge (le_of_lt hx')

section
variable [LocallyCompactSpace X] [SigmaCompactSpace X]

theorem IsStein.piece (H : IsStein A) {K : Set X} (hk : IsCompact K) :
    ∃ P : Piece A, K ⊆ P.inner := by
  let L := CompactExhaustion.choice X
  obtain ⟨n,hn⟩ := L.exists_superset_of_isCompact (H.convex K hk)
  let B := L (n+1)
  have hb : IsCompact B := L.isCompact _
  have hi : A.hull K ⊆ interior B := hn.trans (L.subset_interior_succ n)
  obtain ⟨I,fi,s,hs⟩ := H.ready hb
  obtain ⟨J,fj,t,r,R,hr,hK,hb'⟩ := barrier hb hi
  have hau (i : I) : ∃ a : ℝ, ∀ x ∈ K, ‖A.val (s i) x‖ < a := by
    obtain ⟨b,hb⟩ := hk.bddAbove_image (A.continuous (s i)).norm.continuousOn
    exact ⟨b+1,fun x hx => (hb ⟨x,hx,rfl⟩).trans_lt (lt_add_one _)⟩
  choose a ha using hau
  let u : I ⊕ J → A.Global := Sum.elim s t
  let P : Piece A := {
    I := I ⊕ J
    finite := inferInstance
    s := u
    r := Sum.elim a r
    R := Sum.elim (fun i => a i+1) R
    room := by rintro (i|j); exact lt_add_one _; exact hr j
    B := B
    compact := hb
    ready := hs.more Sum.inl (fun _ => rfl)
    away := fun x hx h => hb' x hx (fun j => h (.inr j)) }
  refine ⟨P,fun x hx => ⟨hi (A.sub_hull K hx),?_⟩⟩
  change P.f x ∈ P.G
  intro i
  rw [Metric.mem_ball,Pi.zero_apply,dist_zero_right]
  cases i with
  | inl i => exact ha i x hx
  | inr j => exact hK _ hx j

end

/-- An exhaustion with enough space on each larger stage to handle the previous compact set. -/
structure Tower (A : Functions X) where
  P : ℕ → Piece A
  link : ∀ n, (P n).B ⊆ (P (n+1)).inner
  cover : ∀ x : X, ∃ n, x ∈ (P n).inner

theorem IsStein.tower [LocallyCompactSpace X] [SigmaCompactSpace X] (H : IsStein A) : Nonempty (Tower A) := by
  let L := CompactExhaustion.choice X
  obtain ⟨Q,hQ⟩ := H.piece (L.isCompact 0)
  choose next hn using fun (n : ℕ) (P : Piece A) =>
    H.piece (P.compact.union (L.isCompact (n+1)))
  let P := Nat.rec (motive := fun _ => Piece A) Q next
  refine ⟨⟨P,fun n _ hx => hn n (P n) (.inl hx),?_⟩⟩
  intro x
  obtain ⟨n,hx⟩ := L.exists_mem x
  exact ⟨n+1,hn n (P n) (.inr (L.subset_succ _ hx))⟩

namespace Tower
variable (E : Tower A)
abbrev L (n : ℕ) := (E.P n).inner
theorem space (n : ℕ) : (E.P n).outer ≤ E.L (n+1) :=
  fun _ hx => E.link _ ((E.P _).to_B hx)
theorem inc (n : ℕ) : E.L n ≤ E.L (n+1) := (E.P n).inner_le.trans (E.space n)
theorem mono : Monotone E.L := monotone_nat_of_le_succ E.inc
end Tower

end Oka.Stein
