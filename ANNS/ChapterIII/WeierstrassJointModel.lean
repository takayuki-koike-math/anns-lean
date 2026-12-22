module

public import ANNS.ChapterIII.WeierstrassHeightModel

/-! # Combining independent compact models through shared coordinates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {X E F G : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : X → E} {g : X → F} {a : E → G} {b : F → G}

theorem Presented.merge [FiniteDimensional ℝ G] (hf : Presented f) (hg : Presented g)
    (ha : ∀ x, AnalyticAt ℝ a (f x)) (hb : ∀ x, AnalyticAt ℝ b (g x))
    (he : ∀ x, a (f x) = b (g x)) (hi : Function.Injective (a ∘ f)) :
    Presented (fun x => (f x,g x)) := by
  obtain ⟨hg,P,hp,ht⟩ := hg
  let Q (y z : E × F) := P y.2 z.2 ∧ (a y.1 = b y.2 ↔ a z.1 = b z.2)
  have hq (x) : Rule (f x,g x) Q := by
    let p := (f x,g x)
    exact (Rule.comp ((ContinuousLinearMap.snd ℝ E F).analyticAt p) (hp x)).and
      (equal_rule ((ha x).comp_of_eq ((ContinuousLinearMap.fst ℝ E F).analyticAt p) rfl)
        ((hb x).comp_of_eq ((ContinuousLinearMap.snd ℝ E F).analyticAt p) rfl))
  refine hf.extend hg.continuous hq ?_
  intro Y _ _ u v _ hv hr y z hy
  obtain ⟨x,hx⟩ := ht Y v hv (fun i j => (hr i j).1) y z ⟨u y,hy.symm⟩
  have he' : a (f (u z)) = b (v z) := (hr y z).2.mp ((he _).trans (congrArg b hy.symm))
  have hx' : u z = x := hi (he'.trans ((congrArg b hx.symm).trans (he x).symm))
  exact hx.symm.trans (congrArg g hx'.symm)

theorem Choices.comp {u : E → ℝ} {q : F → E} {x : F} (h : Choices (q x) u)
    (hq : AnalyticAt ℝ q x) : Choices x (u ∘ q) := by
  obtain ⟨I,t,p,A,hp,ha,he⟩ := h
  exact ⟨I,t,p ∘ q,fun i => A i ∘ q,Rule.comp (P := fun y z => p y = p z) hq hp,fun i => (ha i).comp hq,
    hq.continuousAt.eventually he⟩

theorem Presented.add_patches (hf : Presented f) {I : Type} [Fintype I] {u : E → I → ℝ}
    (hu : ∀ i, Patch (fun y => u y i)) : Presented (fun x => (f x,u (f x))) := by
  have hc : Continuous u := continuous_pi fun i => (hu i).continuous
  refine hf.graph (hc.comp hf.1.continuous) (A := u) (fun _ => rfl) ?_
  intro x
  let p := (f x,u (f x))
  let D (i : I) (y : E × (I → ℝ)) := y.2 i - u y.1 i
  have hd (i : I) : Choices p (D i) := by
    have ha : AnalyticAt ℝ (fun y : E × (I → ℝ) => y.2 i) p :=
      ((ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).analyticAt _).comp
        ((ContinuousLinearMap.snd ℝ E (I → ℝ)).analyticAt _)
    have hb := Choices.comp (q := Prod.fst) (x := p) ((hu i).choices _)
      ((ContinuousLinearMap.fst ℝ E (I → ℝ)).analyticAt _)
    exact (Choices.single ha).combine hb (u := (· - ·)) fun _ _ h k => h.sub k
  have hr := Rule.all (P := fun i y z => MatchSign (D i y) (D i z)) (fun i => (hd i).sign)
  refine hr.imp ?_
  intro y z he
  rw [funext_iff,funext_iff]
  exact forall_congr' fun i => by simpa only [D,sub_eq_zero] using (he i).zero

theorem Presented.patched_heights (hf : Presented f) {n : ℕ} {u : E → Fin n → ℝ}
    (hu : ∀ i, Patch (fun y => u y i)) :
    Presented (fun x => ((f x,u (f x)),heights (fun i => (u (f x) i : ℂ)))) := by
  let v (p : E × (Fin n → ℝ)) (i : Fin n) : ℂ := p.2 i
  apply (hf.add_patches hu).add_heights (a := v)
  intro x
  apply (analyticAt_pi_iff (f := fun i y => v y i)).mpr
  intro i
  exact (Complex.ofRealCLM.analyticAt _).comp
    (((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).analyticAt _).comp
      ((ContinuousLinearMap.snd ℝ E (Fin n → ℝ)).analyticAt _))

end ANNS.ChapterIII.Triangulations.WeierstrassLift
