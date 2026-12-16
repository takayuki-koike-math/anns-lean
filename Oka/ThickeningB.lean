module

public import Oka.LayerVanishing
public import Oka.TowerDifferences

/-! Theorem B for nilpotent thickenings of Stein spaces. The order of nilpotence
may be unbounded on the whole space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Thickening
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (D : Thickening R A)


variable [T2Space X]

def toBase (M : SheafOfModules.{0} R) : ∀ k, ab (D.layer M k) ⟶ ab M :=
  Nat.rec (motive := fun k => ab (D.layer M k) ⟶ ab M) (𝟙 (ab M))
    (fun k j => (D.seq (D.layer M k)).f ≫ j)

omit [T2Space X] in
theorem toBase_succ (M : SheafOfModules.{0} R) (k : ℕ) (t : ASec (ab (D.layer M (k+1))) U) :
    aa (D.toBase M (k+1)) U t =
      aa (D.toBase M k) U (aa (D.seq (D.layer M k)).f U t) := rfl

include D in
theorem telescope (E : Tower A) (H : IsStein A) (hm : Coherent R M) : E.Telescopes (ab M) := by
  have h (k : ℕ) (d : E.Rows (ab (D.layer M k))) :
      ∃ (b : E.Rows (ab (D.layer M k))) (e : E.Rows (ab (D.layer M (k+1)))), ∀ n,
        b n = d n + E.down (ab (D.layer M k)) (b (n+1)) -
          (show ASec (ab (D.layer M k)) (E.L n) from aa (D.seq (D.layer M k)).f (E.L n) (e n)) := by
    have hc := D.layer_coherent hm k
    exact E.adjust _ (D.seq_exact (D.layer M k))
      (E.coherent_telescopes H (D.graded_coherent hc)) (fun n => D.stage_lift (E.P n) H hc) d
  choose b e he using h
  intro d
  let t : ∀ k, E.Rows (ab (D.layer M k)) :=
    Nat.rec (motive := fun k => E.Rows (ab (D.layer M k))) d e
  let v : ℕ → E.Rows (ab M) := fun k n => aa (D.toBase M k) _ (t k n)
  let w : ℕ → E.Rows (ab M) := fun k n => aa (D.toBase M k) _ (b k (t k) n)
  apply E.telescope_sum d v w (fun _ => rfl)
  · intro k n
    have h' := congrArg (aa (D.toBase M k) (E.L n)) (he k (t k) n)
    simp only [map_sub,map_add,Tower.down,← rr_aa] at h'
    exact h'
  · intro n
    obtain ⟨N,hN⟩ := D.terminal M (E.P n).compact
    refine ⟨N,fun k hk => ?_⟩
    have hh : Subsingleton (ASec (ab (D.layer M k)) (E.L n)) :=
      hN k hk _ (fun _ hx => (E.P n).to_B ((E.P n).inner_le hx))
    unfold w v
    rw [hh.elim (b k (t k) n) 0,hh.elim (t k n) 0,map_zero]
    exact ⟨rfl,rfl⟩

variable [LocallyCompactSpace X] [SigmaCompactSpace X]

include D in
theorem theoremB (H : IsStein A) (hm : Coherent R M) {q : ℕ} (hq : 0 < q) :
    Subsingleton (((SheafOfModules.toSheaf R).obj M).H q) := by
  obtain ⟨E⟩ := H.tower
  cases q with
  | zero => exact (lt_irrefl _ hq).elim
  | succ n =>
    have ha : E.Acyclic (ab M) := fun i => D.stage (E.P i) H hm
    exact E.vanish ha (Small := fun _ _ => True) (fun _ _ => ⟨0,trivial⟩)
      (fun d _ => D.telescope E H hm d) n

theorem global_lift (H : IsStein A) (hm : Coherent R M) :
    Function.Surjective (D.q M ⊤) :=
  lift_of_vanish (D.seq_exact M) (D.theoremB H (D.part_coherent hm) Nat.one_pos)

end Oka.Stein.Thickening
