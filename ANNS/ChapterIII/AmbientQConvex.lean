module

public import ANNS.ChapterIII.LeviIndexPull
public import ANNS.ChapterIII.PshStrictEmbedding
public import ANNS.ChapterIII.LocalLogPotential

/-! # ANNS III.2.150. Ambient functions, q = 1, weak pullbacks and the corrected change of embedding -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity

open ComplexTangent Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.Space Set Filter
open scoped ContDiff Topology ComplexOrder
open Oka.Stein
variable {n m k q : ℕ} {s : Strength} {S T : Set (H n)} {f g : H n → ℝ} {z : H n}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {B : Functions Y} {x : X} {u : X → ℝ} {W : Set X}

/-- The pointwise criterion in an open coordinate space. -/
def Test (s : Strength) (q : ℕ) (f : H n → ℝ) (z : H n) : Prop :=
  ContDiffAt ℝ 2 f z ∧ Pass s q (Strict.matrix f z)

/-- For a space germ the condition must hold on an ambient neighbourhood. -/
def ambient (s : Strength) (q : ℕ) : Condition ℝ :=
  fun _ S f => ∀ z ∈ S, Test s q f z

theorem Test.planes (e : ContDiffAt ℝ 2 f z) :
    Test s q f z ↔ ∃ P : Submodule ℂ (H n),
      Module.finrank ℂ P = n + 1 - q ∧ OnPlane s (Strict.matrix f z) P :=
  (and_iff_right e).trans (pass_iff (hermitian e))

theorem Test.congr (h : Test s q f z) (e : f =ᶠ[𝓝 z] g) : Test s q g z := by
  have t : Strict.matrix f z = Strict.matrix g z :=
    FubiniStudy.hessian_congr (e.fun_comp (fun r : ℝ => (r : ℂ)))
  exact ⟨h.1.congr_of_eventuallyEq e.symm, t ▸ h.2⟩

theorem Test.weak (h : Test s q f z) : Test .weak q f z := ⟨h.1,h.2.weak⟩

theorem Test.mono (h : Test s q f z) (i : q ≤ k) : Test s k f z := ⟨h.1,h.2.mono i⟩

theorem test_vacuous (s : Strength) (i : n < q) : Test s q f z ↔ ContDiffAt ℝ 2 f z :=
  ⟨fun h => h.1,fun h => ⟨h,vacuous _ _ i⟩⟩

theorem ambient_restricts (s : Strength) (q : ℕ) : Restricts (ambient s q) :=
  fun i h z hz => h z (i hz)

theorem ambient_iff (o : IsOpen S) :
    ambient s q n S f ↔ ContDiffOn ℝ 2 f S ∧ ∀ z ∈ S, Pass s q (Strict.matrix f z) :=
  ⟨fun h => ⟨fun _ j => (h _ j).1.contDiffWithinAt,fun _ j => (h _ j).2⟩,
    fun h _ j => ⟨h.1.contDiffAt (o.mem_nhds j),h.2 _ j⟩⟩

theorem strong_one (o : IsOpen S) :
    ambient .strong 1 n S f ↔ joint 2 strict n S f := by
  rw [ambient_iff o]
  change _ ↔ ContDiffOn ℝ 2 f S ∧ StrictOn S (Plane.ofReal f)
  refine and_congr_right fun e => ?_
  rw [strict_iff o e]
  exact forall_congr' fun _ => forall_congr' fun i =>
    pass_one_strong (hermitian (e.contDiffAt (o.mem_nhds i)))

theorem weak_one (o : IsOpen S) :
    ambient .weak 1 n S f ↔ joint 2 ps n S f := by
  rw [ambient_iff o]
  change _ ↔ ContDiffOn ℝ 2 f S ∧ Psh S (Plane.ofReal f)
  refine and_congr_right fun e => ?_
  rw [proposition_2_81 o e]
  exact forall_congr' fun _ => forall_congr' fun i =>
    pass_one_weak (hermitian (e.contDiffAt (o.mem_nhds i)))

theorem weak_stable (q : ℕ) : Stable (ambient .weak q) := by
  intro n m S T F f _ _ j l p z hz
  obtain ⟨d,e⟩ := p _ (l hz)
  exact ⟨d.comp z ((j z hz).contDiffAt.restrict_scalars ℝ),weak_pull d (j z hz) e⟩

theorem Test.correct {F : H m → H n} {G : H n → H m} {y : H m}
    (h : Test s q f (F y)) (i : AnalyticAt ℂ F y) (j : AnalyticAt ℂ G (F y)) :
    Test s q ((f ∘ F) + square ∘ defect F G) y :=
  ⟨(h.1.comp y (i.contDiffAt.restrict_scalars ℝ)).add
    (square_c2.contDiffAt.comp y ((defect_analytic i j).contDiffAt.restrict_scalars ℝ)),
    corrected_pull h.1 i j h.2⟩

end ANNS.ChapterIII.QConvexity
