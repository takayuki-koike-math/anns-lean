module

public import Oka.Polyhedra

/-! An exhaustion with a finite set of coordinate functions small on the inner
polydisc and large on the next compact shell. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {d : ℕ} {K B : Set X}


/-- Normalized separation by powers of a global holomorphic function. -/
theorem peak (H : IsStein A) (hK : K.Nonempty) (hp : p ∉ A.hull K) :
    ∃ s : A.Global, (∀ x ∈ K, ‖A.val s x‖ < 1/4) ∧ 6 < ‖A.val s p‖ := by
  unfold Functions.hull at hp
  simp only [mem_ofPred_eq] at hp
  push Not at hp
  obtain ⟨s,b,hs,he⟩ := hp
  obtain ⟨r,hbr,hr⟩ := exists_between he
  have hb : 0 ≤ b := (norm_nonneg _).trans (hs _ hK.choose_spec)
  have hr' : 0 < r := hb.trans_lt hbr
  have hg := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hr').mpr hr)).eventually
    (eventually_gt_atTop 6)
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb hr'.le)
    ((div_lt_one hr').mpr hbr)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))
  obtain ⟨m,hm,hm'⟩ := (hg.and hl).exists
  let g := fun z : Unit → ℂ => (z () / (r : ℂ)) ^ m
  obtain ⟨a,ha⟩ := H.calculus (fun _ => s) ⊤ g (fun x _ => by
    exact (((ContinuousLinearMap.proj () : (Unit → ℂ) →L[ℂ] ℂ).analyticAt _).div
      analyticAt_const (by exact_mod_cast hr'.ne')).pow _)
  have h (x : X) : ‖A.val a x‖ = (‖A.val s x‖ / r)^m := by
    change ‖A.ev ⟨x,trivial⟩ a‖ = _
    rw [ha]
    unfold g
    rw [norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr']
    rfl
  refine ⟨a,fun x hx => ?_,by rw [h]; exact hm⟩
  rw [h]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hr'.le)
    (div_le_div_of_nonneg_right (hs x hx) hr'.le) _) hm'

def Piece.Protects (P : Piece A) (Q : Set X) :=
  ∀ x ∈ Q, ∃ i, P.r i = 1/4 ∧ 6 < ‖A.val (P.s i) x‖

theorem protected_piece (H : IsStein A) {C : Set X} (hk : IsCompact K)
    (hne : K.Nonempty) (hb : IsCompact B) (hc : IsCompact C) (hj : B ⊆ C)
    (hi : A.hull K ⊆ interior B) :
    ∃ P : Piece A, P.B = B ∧ K ⊆ P.inner ∧ P.Protects (C \ interior B) := by
  let Q := C \ interior B
  choose f hf hf' using fun x : Q => peak H hne (p := x.val) (fun hx => x.property.2 (hi hx))
  obtain ⟨T,ht⟩ := (hc.diff isOpen_interior).elim_finite_subcover
    (fun i => {x | 6 < ‖A.val (f i) x‖})
    (fun i => isOpen_lt continuous_const (A.continuous _).norm)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hf' ⟨x,hx⟩⟩)
  obtain ⟨I,fi,s,hs⟩ := H.ready hb
  have hau (i : I) : ∃ a : ℝ, ∀ x ∈ K, ‖A.val (s i) x‖ < a := by
    obtain ⟨b,hb⟩ := hk.bddAbove_image (A.continuous (s i)).norm.continuousOn
    exact ⟨b+1,fun x hx => (hb ⟨x,hx,rfl⟩).trans_lt (lt_add_one _)⟩
  choose a ha using hau

  let u : I ⊕ T → A.Global := Sum.elim s (fun i => f i.val)
  let P : Piece A := {
    I := I ⊕ T
    finite := inferInstance
    s := u
    r := Sum.elim a (fun _ => 1/4)
    R := Sum.elim (fun i => a i+1) (fun _ => 1)
    room := by rintro (i|j); exact lt_add_one _; norm_num
    B := B
    compact := hb
    ready := hs.more Sum.inl (fun _ => rfl)
    away := by
      intro x hx h
      by_contra h'
      obtain ⟨i,hT,hx'⟩ := mem_iUnion₂.mp (ht ⟨hj hx,h'⟩)
      exact (not_lt_of_ge (show 6 < ‖A.val (f i) x‖ from hx').le)
        ((h (.inr ⟨i,hT⟩)).trans (by norm_num)) }
  refine ⟨P,rfl,fun x hx => ⟨hi (A.sub_hull K hx),?_⟩,?_⟩
  · intro i
    rw [Metric.mem_ball,Pi.zero_apply,dist_zero_right]
    cases i with
    | inl i => exact ha i x hx
    | inr j => exact hf _ _ hx
  · intro x hx
    obtain ⟨i,hT,hx'⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨.inr ⟨i,hT⟩,rfl,hx'⟩

structure ShellTower (A : Functions X) extends Tower A where
  C : ℕ → Set X
  compact : ∀ n, IsCompact (C n)
  inside : ∀ n, C n ⊆ (P n).inner
  outside : ∀ n, (P n).B = C (n+1)
  protects : ∀ n, (P n).Protects (C (n+2) \ interior (C (n+1)))

namespace ShellTower
variable (E : ShellTower A)

def shell (n : ℕ) := E.C (n+2) \ interior (E.C (n+1))
theorem shell_compact (n : ℕ) : IsCompact (E.shell n) :=
  (E.compact _).diff isOpen_interior
theorem step (n : ℕ) : E.C n ⊆ E.C (n+1) := by
  rw [← E.outside]
  exact fun _ hx => (E.P n).to_B ((E.P n).inner_le (E.inside n hx))
theorem monoC : Monotone E.C := monotone_nat_of_le_succ E.step
theorem exists_shell (n : ℕ) (x : X) (hx : x ∉ E.C (n+1)) :
    ∃ m, n ≤ m ∧ x ∈ E.shell m := by
  obtain ⟨k,hk⟩ := E.cover x
  have h : x ∈ E.C (k+1) := by
    rw [← E.outside]
    exact (E.P k).to_B ((E.P k).inner_le hk)
  clear hk
  induction k with
  | zero => exact (hx (E.monoC (by omega) h)).elim
  | succ k ih =>
    by_cases ht : x ∈ E.C (k+1)
    · exact ih ht
    · exact ⟨k,le_of_not_gt (fun hkn => hx (E.monoC (by omega) h)),
        h,fun h' => ht (interior_subset h')⟩

end ShellTower

theorem IsStein.shellTower [LocallyCompactSpace X] [SigmaCompactSpace X] [Nonempty X]
    (H : IsStein A) : Nonempty (ShellTower A) := by
  let L := CompactExhaustion.choice X
  let p := Classical.arbitrary X
  obtain ⟨k,hk⟩ := L.exists_mem p
  choose u hu using fun n => L.exists_superset_of_isCompact (H.convex (L n) (L.isCompact n))
  let a : ℕ → ℕ := Nat.rec k (fun n b => u b + 1 + (n+1))
  have hL : Monotone L := monotone_nat_of_le_succ L.subset_succ
  let C := fun n => L (a n)
  have hc (n) : IsCompact (C n) := L.isCompact _
  have hi (n) : A.hull (C n) ⊆ interior (C (n+1)) :=
    (hu (a n)).trans ((L.subset_interior_succ _).trans
      (interior_mono (hL (Nat.le_add_right _ _))))
  have hj (n) : C n ⊆ C (n+1) := ((A.sub_hull _).trans (hi n)).trans interior_subset
  have hp (n) : (C n).Nonempty := ⟨p,monotone_nat_of_le_succ hj (Nat.zero_le n) hk⟩
  choose P ho hb h' using fun n => protected_piece H (hc n) (hp n)
    (hc (n+1)) (hc (n+2)) (hj (n+1)) (hi n)
  have hlink (n) : (P n).B ⊆ (P (n+1)).inner := by rw [ho]; exact hb (n+1)
  refine ⟨⟨⟨P,hlink,?_⟩,C,hc,hb,ho,h'⟩⟩
  intro x
  obtain ⟨n,hx⟩ := L.exists_mem x
  exact ⟨n+1,hb (n+1) (hL (by change n ≤ u (a n) + 1 + (n+1); omega) hx)⟩

end Oka.Stein
