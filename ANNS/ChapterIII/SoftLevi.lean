module

public import ANNS.ChapterIII.SoftFinite
public import ANNS.ChapterIII.StrictRegularizedMax

/-! # ANNS III.2.113, 135. The Levi lower bound survives a finite smooth maximum. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open ANNS.RegularizedMax Set Function Filter Topology
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.Plurisubharmonic
open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic Chain
open ANNS.ChapterIII.Gradient.Complexification
open scoped ComplexOrder ComplexConjugate Matrix

variable {ι : Type} {n m : ℕ} {x : H n} {M : OneOne.Mat n}

theorem softMax_gradient [Nonempty (Fin m)] (j : ℕ) (p : R m) :
    ∑ i, coeff (softMax j) p i = 1 := by
  apply translation_sum ((softMax_smooth j).differentiable (by simp) p)
  intro t
  have he : p + t • (1 : R m) = fun i => p i + t := by ext; simp
  rw [he, softMax_add]

theorem softMax_matrix [Nonempty (Fin m)] (j : ℕ) {G : H n → R m}
    (hG : ContDiffAt ℝ 2 G x)
    (hM : ∀ i, (Strict.matrix (component G i) x - M).PosSemidef) :
    (Strict.matrix (softMax j ∘ G) x - M).PosSemidef := by
  have hq : ContDiff ℝ 2 (softMax (ι := Fin m) j) := (softMax_smooth j).of_le (by simp)
  have h0 := coeff_nonneg isOpen_univ hq.contDiffOn
    ((softMax_mono j).monotoneOn _) (mem_univ (G x))
  have h1 : (∑ i, coeff (softMax j) (G x) i • (Strict.matrix (component G i) x - M)).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => (hM i).smul (h0 i)
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, softMax_gradient,
    one_smul] at h1
  rw [multi_pull hG hq.contDiffAt, add_sub_right_comm]
  exact h1.add (outer_matrix_nonneg isOpen_univ hq.contDiffOn (softMax_convex _) (mem_univ _))

theorem finite_matrix [Fintype ι] [Nonempty ι] (j : ℕ) {G : H n → ι → ℝ}
    (hG : ∀ i, ContDiffAt ℝ 2 (fun y => G y i) x)
    (hM : ∀ i, (Strict.matrix (fun y => G y i) x - M).PosSemidef) :
    (Strict.matrix (softMax j ∘ G) x - M).PosSemidef := by
  let e := (Fintype.equivFin ι).symm
  let _ : Nonempty (Fin (Fintype.card ι)) := e.nonempty
  let F : H n → R (Fintype.card ι) := fun y => G y ∘ e
  have he : softMax j ∘ G = softMax j ∘ F :=
    funext fun y => (softMax_equiv e j (G y)).symm
  rw [he]
  exact softMax_matrix j (contDiffAt_pi.mpr fun i => hG (e i)) fun i => hM (e i)

theorem finSoft_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {s : Finset ι} (hs : s.Nonempty) (j : ℕ) {G : E → ι → ℝ}
    (hG : ∀ i ∈ s, ContDiffAt ℝ ∞ (fun y => G y i) x) :
    ContDiffAt ℝ ∞ (fun y => finSoft s j (G y)) x := by
  let _ : Nonempty ↥s := Finset.nonempty_coe_sort.mpr hs
  simp only [finSoft_eq hs]
  exact (softMax_smooth j).contDiffAt.comp x
    (f := fun y (i : s) => G y i.val) (contDiffAt_pi.mpr fun i => hG i i.property)

theorem finSoft_matrix {s : Finset ι} (hs : s.Nonempty) (j : ℕ) {G : H n → ι → ℝ}
    (hG : ∀ i ∈ s, ContDiffAt ℝ 2 (fun y => G y i) x)
    (hM : ∀ i ∈ s, (Strict.matrix (fun y => G y i) x - M).PosSemidef) :
    (Strict.matrix (fun y => finSoft s j (G y)) x - M).PosSemidef := by
  let _ : Nonempty ↥s := Finset.nonempty_coe_sort.mpr hs
  simp only [finSoft_eq hs]
  exact finite_matrix (G := fun y (i : s) => G y i.val) j
    (fun i => hG i i.property) (fun i => hM i i.property)

end ANNS.ChapterIII.MetricRegularization

