module

public import ANNS.ChapterIII.WeierstrassJointModel

/-! # Coordinates visible in a common finite-dimensional presentation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {X E F G H : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : X → E} {g : X → F} {u : X → G}

/-- The retained coordinates d distinguish the points of the parameter space.
Other coordinates can use different finite auxiliary variables. -/
def Known (d : X → E) (g : X → F) : Prop :=
  Function.Injective d ∧
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : FiniteDimensional ℝ B)
      (p : X → B) (a : B → E) (b : B → F),
      Presented p ∧ (∀ x, AnalyticAt ℝ a (p x)) ∧ (∀ x, AnalyticAt ℝ b (p x)) ∧
      (∀ x, a (p x) = d x) ∧ ∀ x, b (p x) = g x

theorem Known.continuous (h : Known d g) : Continuous g := by
  obtain ⟨_,B,i,j,k,p,a,b,hp,_,hb,_,he⟩ := h
  rw [show g = b ∘ p from (funext he).symm]
  exact continuous_iff_continuousAt.mpr fun x => (hb x).continuousAt.comp hp.1.continuous.continuousAt

theorem Known.map (h : Known d g) {q : F → G} (hq : ∀ x, AnalyticAt ℝ q (g x)) :
    Known d (fun x => q (g x)) := by
  obtain ⟨hi,B,i,j,k,p,a,b,hp,ha,hb,h1,h2⟩ := h
  exact ⟨hi,B,i,j,k,p,a,q ∘ b,hp,ha,fun x => (hq x).comp_of_eq (hb x) (h2 x),h1,
    fun x => congrArg q (h2 x)⟩

theorem Known.map_eq (h : Known d g) {q : F → G} (hq : ∀ x, AnalyticAt ℝ q (g x))
    (he : ∀ x, q (g x) = u x) : Known d u := by
  rw [← funext he]
  exact h.map hq

theorem Known.extend [FiniteDimensional ℝ G] (h : Known d g) (hu : Continuous u)
    {Q : F × G → F × G → Prop} (hr : ∀ x, Rule (g x,u x) Q)
    (he : ∀ (Y : Type) [TopologicalSpace Y] [PreconnectedSpace Y] (v : Y → X) (w : Y → G),
      Continuous v → Continuous w → (∀ y z, Q (g (v y),w y) (g (v z),w z)) →
      ∀ y z, w y = u (v y) → w z = u (v z)) : Known d u := by
  obtain ⟨hi,B,i,j,k,p,a,b,hp,ha,hb,h1,h2⟩ := h
  let r (y : B × G) := (b y.1,y.2)
  let Q' (y z : B × G) := Q (r y) (r z)
  have hf (x) : Rule (p x,u x) Q' := by
    have hr' : Rule (r (p x,u x)) Q := by
      change Rule (b (p x),u x) Q
      rw [h2]
      exact hr x
    have ha' : AnalyticAt ℝ r (p x,u x) :=
      ((hb x).comp_of_eq ((ContinuousLinearMap.fst ℝ B G).analyticAt _) rfl).prod
        ((ContinuousLinearMap.snd ℝ B G).analyticAt _)
    exact Rule.comp ha' hr'
  have hc : Presented (fun x => (p x,u x)) := by
    refine hp.extend hu hf ?_
    intro Y _ _ v w hv hw ht
    refine he Y v w hv hw ?_
    intro y z
    simpa only [Q',r,h2] using ht y z
  exact ⟨hi,B × G,inferInstance,inferInstance,inferInstance,_,a ∘ Prod.fst,Prod.snd,hc,
    fun x => (ha x).comp_of_eq ((ContinuousLinearMap.fst ℝ B G).analyticAt _) rfl,
    fun _ => (ContinuousLinearMap.snd ℝ B G).analyticAt _,h1,fun _ => rfl⟩

theorem Known.graph [FiniteDimensional ℝ G] (h : Known d g) (hu : Continuous u)
    {L : F → G → Prop} (he : ∀ x z, L (g x) z ↔ z = u x)
    (hr : ∀ x, Rule (g x,u x) (fun y z : F × G => L y.1 y.2 ↔ L z.1 z.2)) : Known d u := by
  refine h.extend hu hr ?_
  intro Y _ _ v w _ _ ht y z hy
  exact (he _ _).mp ((ht y z).mp ((he _ _).mpr hy))

variable [FiniteDimensional ℝ E]

theorem Presented.known (h : Presented d) : Known d d :=
  ⟨h.1.injective,E,inferInstance,inferInstance,inferInstance,d,id,id,h,
    fun _ => analyticAt_id,fun _ => analyticAt_id,fun _ => rfl,fun _ => rfl⟩

theorem Known.pair (hg : Known d g) (hu : Known d u) : Known d (fun x => (g x,u x)) := by
  obtain ⟨hi,B,i,j,k,p,a,b,hp,ha,hb,h1,h2⟩ := hg
  obtain ⟨_,D,i',j',k',q,c,l,hq,hc,hl,h3,h4⟩ := hu
  have he := hp.merge hq ha hc (fun x => (h1 x).trans (h3 x).symm)
    (by rw [show a ∘ p = d from funext h1]; exact hi)
  exact ⟨hi,B × D,inferInstance,inferInstance,inferInstance,_,a ∘ Prod.fst,
    fun z => (b z.1,l z.2),he,
    fun x => (ha x).comp_of_eq ((ContinuousLinearMap.fst ℝ B D).analyticAt _) rfl,
    fun x => ((hb x).comp_of_eq ((ContinuousLinearMap.fst ℝ B D).analyticAt _) rfl).prod
      ((hl x).comp_of_eq ((ContinuousLinearMap.snd ℝ B D).analyticAt _) rfl),h1,
    fun x => Prod.ext (h2 x) (h4 x)⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
