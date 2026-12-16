module

public import Oka.SteinWeights
public import Oka.SteinApproximation

/-! Oka–Cartan B on Stein spaces. Convergent tails solve the degree-one obstruction
and retain interpolation data for Theorem A. -/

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
variable {M : SheafOfModules.{0} A.R} {E : Tower A}

namespace Frame
variable {F : Frame E M}


variable {H ε C : ℕ → ℝ} {m : ∀ n, F.matrix n} {b : ∀ n, F.Row n} {S : Set X}

theorem sum_rows (hA : IsStein A) (hm : ∀ n, F.bounded n (m n) (H n))
    (hc' : ∀ n, 0 < C n) (hl : Control E C)
    (he : ∀ n, 0 < ε n) (h : F.Rate (fun n => C n * H n) ε)
    (hz : ∀ n, F.ZeroOn S n (b n)) (hb : ∀ n i, (E.P n).Lift (b n i) (ε n)) :
    ∃ c : ∀ n, F.Row n, (∀ n, F.ZeroOn S n (c n)) ∧
      ∀ n, c n = b n + F.down n (m n) (c (n+1)) := by
  have hs := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  choose c hc using fun n (i : F.J n) =>
    Piece.lift_series hA (P := E.P n) (a := fun k => F.terms m b k n i)
      (hs.mul_left (ε n)) (fun k => term_bound hm hc' hl he h hb k n i)
  refine ⟨c,?_,?_⟩
  · intro n i x hx
    rw [← (hc n i x).tsum_eq]
    have h0 (k : ℕ) : A.ev x (F.terms m b k n i) = 0 := term_zero hz k n i x hx
    simp only [h0,tsum_zero]
  intro n
  funext i
  apply A.ext
  intro x
  let y : E.L (n+1) := ⟨x.val,E.inc n x.property⟩
  rw [Pi.add_apply,map_add,eval_down,← (hc n i x).tsum_eq,
    (hc n i x).summable.tsum_eq_zero_add]
  simp only [terms,eval_down]
  congr 1
  have ha (j : F.J (n+1)) := (hc (n+1) j y).mul_right (A.ev x (m n j i))
  exact (Summable.tsum_finsetSum (s := Finset.univ) (fun j _ => (ha j).summable)).trans
    (Finset.sum_congr rfl (fun j _ => (ha j).tsum_eq))


/-- The tail is expressed in the original generators, with coefficients vanishing on S. -/
def Tails (F : Frame E M) (S : Set X) (ε : ℕ → ℝ) : Prop :=
  ∀ d : ∀ n, ASec (forgetMod M) (E.L n), (∀ n, F.Small S ε n (d n)) →
    ∃ c : ∀ n, F.Row n, (∀ n, F.ZeroOn S n (c n)) ∧
      ∀ n, F.combine n (c n) = d n + E.down (forgetMod M) (F.combine (n+1) (c (n+1)))

theorem sum (hA : IsStein A) (hl : ∀ n, F.Links n (m n))
    (hm : ∀ n, F.bounded n (m n) (H n))
    (hc' : ∀ n, 0 < C n) (ht : Control E C)
    (he : ∀ n, 0 < ε n) (h : F.Rate (fun n => C n * H n) ε) :
    F.Tails S ε := by
  intro d hd
  choose b hb hz hb' using hd
  obtain ⟨c,hz',hc⟩ := sum_rows hA hm hc' ht he h hz hb'
  refine ⟨c,hz',fun n => ?_⟩
  rw [hc n,map_add,hb,F.combine_down _ (hl n)]

theorem solution [T2Space X] (F : Frame E M)
    (hA : IsStein A) (hM : Coherent A.R M) (hs : S.Subsingleton) :
    ∃ ε, E.Approx (F.Small S ε) ∧ F.Tails S ε := by
  choose m H hl hh hm using F.link hA hM
  choose C hc ht using fun n => (E.P n).transfer (E.P (n+1)) hA (E.space n)
  obtain ⟨ε,he,hr⟩ := F.weights (fun n => mul_pos (hc n) (hh n))
  exact ⟨ε,F.approx hA hM hs he,sum hA hl hm hc ht he hr⟩

end Frame

theorem Tower.theoremB [T2Space X] (E : Tower A) (H : IsStein A)
    (hM : Coherent A.R M) (n : ℕ) : Subsingleton ((forgetMod M).H (n+1)) := by
  obtain ⟨F⟩ := frames E H hM
  obtain ⟨ε,ha,ht⟩ := F.solution H hM Set.subsingleton_empty
  refine E.vanish (fun j q => (E.P j).vanish H hM q) ha ?_ n
  intro d hd
  obtain ⟨c,_,hc⟩ := ht d hd
  exact ⟨fun k => F.combine k (c k),hc⟩

/-- Derived sheaf cohomology of any coherent module on a Stein space vanishes in
every positive degree. No uniform bound on the embedding dimensions is needed. -/
theorem IsStein.theoremB [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    (H : IsStein A) (hM : Coherent A.R M) {q : ℕ} (hq : 0 < q) :
    Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) := by
  obtain ⟨E⟩ := H.tower
  cases q with
  | zero => exact (lt_irrefl _ hq).elim
  | succ n => exact E.theoremB H hM n

end Oka.Stein
