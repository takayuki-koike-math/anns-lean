module

public import ANNS.ChapterIII.AmbientQConvex
public import ANNS.ChapterIII.PshSpaceOn

/-! # ANNS III.2.150. Independence of the ambient presentation for both q conditions -/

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

abbrev At (A : Functions X) (s : Strength) (q : ℕ) (u : X → ℝ) (x : X) : Prop :=
  Extends A (ambient s q) u x

abbrev On (A : Functions X) (s : Strength) (q : ℕ) (u : X → ℝ) (W : Set X) : Prop :=
  HasOn A (ambient s q) u W

theorem at_iff_closed :
    At A s q u x ↔ ClosedExtension A (ambient s q) u x :=
  closed_iff (ambient_restricts _ _)

theorem at_iff_patch (a : Space.Patch A x) :
    At A s q u x ↔ InPatch a (ambient s q) u := by
  refine ⟨?_,fun h => ⟨a,h⟩⟩
  rintro ⟨b,S,w,o,j,t,e⟩
  obtain ⟨F,G,hf,hg,hb,hz⟩ := a.two_lifts b
  have k : F (a.j x) ∈ S := (show b.j x = F (a.j x) from hb.eq_of_nhds) ▸ j
  obtain ⟨T,d,p,r⟩ := _root_.mem_nhds_iff.mp (hf.eventually_analyticAt.and
    (hf.continuousAt.eventually (hg.eventually_analyticAt.and (o.eventually_mem k))))
  refine ⟨T,(w ∘ F) + square ∘ defect F G,p,r,?_,?_⟩
  · intro z l
    obtain ⟨i,j,m⟩ := d l
    exact (t _ m).correct i j
  filter_upwards [e,hb,hz] with y h i m
  change u y = w (b.j y) at h
  change b.j y = F (a.j y) at i
  change u y = w (F (a.j y)) + square (defect F G (a.j y))
  rw [h,i,m,add_zero]

theorem At.smooth (h : At A s q u x) : CkAt A 2 u x :=
  Extends.mono h (fun _ _ _ b _ i => (b _ i).1.contDiffWithinAt)

theorem At.weak (h : At A s q u x) : At A .weak q u x :=
  Extends.mono h (fun _ _ _ b _ i => (b _ i).weak)

theorem At.mono (h : At A s q u x) (i : q ≤ k) : At A s k u x :=
  Extends.mono h (fun _ _ _ b _ j => (b _ j).mono i)

theorem at_vacuous (a : Space.Patch A x) (s : Strength) (i : a.dim < q) :
    At A s q u x ↔ CkAt A 2 u x := by
  refine ⟨fun h => At.smooth h,fun h => ?_⟩
  obtain ⟨S,f,o,b,c,d⟩ := (in_any (stable_smooth 2) a).mp h
  exact ⟨a,S,f,o,b,fun _ hz => (test_vacuous _ i).mpr
    (ContDiffOn.contDiffAt c (o.mem_nhds hz)),d⟩

theorem at_strong_one : At A .strong 1 u x ↔ CkStrictAt A 2 u x := by
  constructor
  · rintro ⟨a,S,f,o,b,c,d⟩
    exact ⟨a,S,f,o,b,(strong_one o).mp c,d⟩
  rintro ⟨a,S,f,o,b,c,d⟩
  exact ⟨a,S,f,o,b,(strong_one o).mpr c,d⟩

theorem at_weak_one : At A .weak 1 u x ↔ CkPshAt A 2 u x := by
  constructor
  · rintro ⟨a,S,f,o,b,c,d⟩
    exact ⟨a,S,f,o,b,(weak_one o).mp c,d⟩
  rintro ⟨a,S,f,o,b,c,d⟩
  exact ⟨a,S,f,o,b,(weak_one o).mpr c,d⟩

theorem on_strong_one : On A .strong 1 u W ↔ CkStrictOn A 2 u W :=
  forall_congr' fun _ => forall_congr' fun _ => at_strong_one

theorem on_weak_one : On A .weak 1 u W ↔ CkPshOn A 2 u W :=
  forall_congr' fun _ => forall_congr' fun _ => at_weak_one

theorem weak_map {v : Y → ℝ} {φ : X → Y} (e : At B .weak q v (φ x))
    (l : HasLifts A B φ x) (a : Space.Patch A x) : At A .weak q (v ∘ φ) x :=
  Extends.pull e (weak_stable q) l a

end ANNS.ChapterIII.QConvexity
