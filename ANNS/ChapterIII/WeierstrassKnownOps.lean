module

public import ANNS.ChapterIII.WeierstrassKnown

/-! # Closure under finite coordinate expressions and ordered root heights -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {X E F G I : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {d : X → E} {g : X → F} {u : X → G}

theorem Known.retain (h : Known d g) : Known d d := by
  obtain ⟨hi,B,i,j,k,p,a,b,hp,ha,_,h1,_⟩ := h
  exact ⟨hi,B,i,j,k,p,a,a,hp,ha,ha,h1,h1⟩

theorem Known.const (h : Known d g) (c : G) : Known d (fun _ => c) :=
  h.map (q := fun _ => c) (fun _ => analyticAt_const)

theorem Known.fst {p : X → F × G} (h : Known d p) : Known d (fun x => (p x).1) :=
  h.map (q := Prod.fst) fun _ => (ContinuousLinearMap.fst ℝ F G).analyticAt _

theorem Known.snd {p : X → F × G} (h : Known d p) : Known d (fun x => (p x).2) :=
  h.map (q := Prod.snd) fun _ => (ContinuousLinearMap.snd ℝ F G).analyticAt _

theorem Known.eval [Fintype I] {p : X → I → F} (h : Known d p) (i : I) :
    Known d (fun x => p x i) :=
  h.map (q := fun y => y i) fun _ => (ContinuousLinearMap.proj i : (I → F) →L[ℝ] F).analyticAt _

theorem Known.patch {A : F → ℝ} (h : Known d g) (ha : Patch A) :
    Known d (fun x => A (g x)) := by
  refine h.graph (L := fun y z => z = A y) (ha.continuous.comp h.continuous) (fun _ _ => Iff.rfl) ?_
  intro x
  let p := (g x,A (g x))
  have hb := Choices.comp (q := Prod.fst) (x := p) (ha.choices _)
    ((ContinuousLinearMap.fst ℝ F ℝ).analyticAt _)
  have hc := (Choices.single ((ContinuousLinearMap.snd ℝ F ℝ).analyticAt p)).combine hb
    (u := (· - ·)) fun _ _ h k => h.sub k
  refine hc.sign.imp ?_
  intro y z e
  exact sub_eq_zero.symm.trans (e.zero.trans sub_eq_zero)

theorem Known.heights_map {n : ℕ} {a : X → Fin n → ℂ} (h : Known d a) :
    Known d (fun x => heights (a x)) := by
  obtain ⟨hi,B,i,j,k,p,b,c,hp,hb,hc,h1,h2⟩ := h
  exact ⟨hi,B × (Fin n → ℝ),inferInstance,inferInstance,inferInstance,_,b ∘ Prod.fst,
    Prod.snd,hp.add_heights hc,
    fun x => (hb x).comp_of_eq ((ContinuousLinearMap.fst ℝ B (Fin n → ℝ)).analyticAt _) rfl,
    fun x => (ContinuousLinearMap.snd ℝ B (Fin n → ℝ)).analyticAt _,h1,
    fun x => congrArg heights (h2 x)⟩

variable [FiniteDimensional ℝ E] {v : X → F}

theorem Known.add (h : Known d g) (hv : Known d v) : Known d (fun x => g x + v x) :=
  (h.pair hv).map (q := fun p => p.1 + p.2)
    fun _ => ((ContinuousLinearMap.fst ℝ F F).analyticAt _).add ((ContinuousLinearMap.snd ℝ F F).analyticAt _)

theorem Known.sub (h : Known d g) (hv : Known d v) : Known d (fun x => g x - v x) :=
  (h.pair hv).map (q := fun p => p.1 - p.2)
    fun _ => ((ContinuousLinearMap.fst ℝ F F).analyticAt _).sub ((ContinuousLinearMap.snd ℝ F F).analyticAt _)

theorem Known.sum (h : Known d g) (s : Finset I) {A : I → X → G}
    (ha : ∀ i ∈ s, Known d (A i)) : Known d (fun x => ∑ i ∈ s, A i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact h.const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha _ (Finset.mem_insert_self _ _)).add (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)))

theorem Known.pi [Fintype I] (h : Known d g) {A : X → I → G}
    (ha : ∀ i, Known d (fun x => A x i)) : Known d A := by
  let m (i : I) : G →L[ℝ] (I → G) := ContinuousLinearMap.pi
    (fun j => if i = j then ContinuousLinearMap.id ℝ G else 0)
  have hm (x : X) : ∑ i, m i (A x i) = A x := by
    ext j
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [m]
    intro i _ hij
    simp [m,hij]
  have he := h.sum Finset.univ (A := fun i x => m i (A x i)) (fun i _ =>
    (ha i).map (q := m i) (fun _ => (m i).analyticAt _))
  exact (funext hm) ▸ he

end ANNS.ChapterIII.Triangulations.WeierstrassLift
