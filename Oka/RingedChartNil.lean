module

public import Oka.RingedChartReduction

/-! Nilpotence and finite generation of the reduction kernel descend through open charts. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.ReductionChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Ringed.Arrow R S f}
variable {U V W : Opens X} {P Q L : Opens Y} {x : X}
variable {A : Functions X} {B : Functions Y} {T : Thickening R A}
variable {π : S ⟶ B.R} {g : Grauert.Map A B f}
variable (e : ReductionChart σ T g π)
include e

theorem kills {n : ℕ} {a : Coeff S P} (q : (P : Set Y) ⊆ Set.range f)
    (h : Kills T.π n (pull σ P a)) : Kills π n a := by
  induction n generalizing P with
  | zero => exact (e.sections P q).injective ((show pull σ P a = 0 from h).trans (map_zero _).symm)
  | succ n ih =>
    intro Q i b hb
    have t : (Q : Set Y) ⊆ Set.range f := fun _ r => q (i r)
    apply ih t
    rw [map_mul,← pull_res]
    exact h _ (pre_le f i) (pull σ Q b) ((e.kernel t b).mpr hb)

theorem nil (x : X) : ∃ P : Opens Y, f x ∈ P ∧ ∃ n, Kills π n (1 : Coeff S P) := by
  obtain ⟨U,h,n,a⟩ := T.nil x
  obtain ⟨P,t,rfl⟩ := e.image U
  refine ⟨P,h,n,e.kills t ?_⟩
  rw [map_one]
  exact a

theorem finite (x : X) :
    ∃ P : Opens Y, f x ∈ P ∧ ∃ (J : Type) (_ : Fintype J) (a : J → Coeff S P),
      (∀ j, ringPart π P (a j) = 0) ∧
      ∀ {Q : Opens Y} (i : Q ≤ P) (b : Coeff S Q), ringPart π Q b = 0 →
        ∀ y ∈ Q, ∃ (L : Opens Y) (k : L ≤ Q), y ∈ L ∧ ∃ c : J → Coeff S L,
          (∑ j, c j * ρ S (k.trans i) (a j)) = ρ S k b := by
  obtain ⟨U,h,J,fJ,a,r,t⟩ := T.finite x
  obtain ⟨P,v,rfl⟩ := e.image U
  choose A d using fun j => (e.sections P v).surjective (a j)
  refine ⟨P,h,J,fJ,A,fun j => (e.kernel v _).mp ?_,?_⟩
  · rw [d]
    exact r j
  intro Q i b hb y hy
  obtain ⟨w,rfl⟩ := v (i hy)
  obtain ⟨V,z,k,c,hc⟩ := t (pre_le f i) (pull σ Q b)
    ((e.kernel (fun _ h => v (i h)) b).mpr hb) w hy
  obtain ⟨L,m,q,rfl⟩ := e.smaller z
  choose C p using fun j => (e.sections L q).surjective (c j)
  refine ⟨L,m,k,C,(e.sections L q).injective ?_⟩
  simp only [map_sum,map_mul,← pull_res,p,d]
  exact hc
end Oka.Grauert.Ringed.ReductionChart
