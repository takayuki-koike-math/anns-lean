module

public import Oka.CutGraph

/-! Graph exactness is stable under adjoining finitely many scalar parameters. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {E F G E' F' G' : Type}
variable [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
variable [AddCommGroup E'] [AddCommGroup F'] [AddCommGroup G']
variable {D : Space E} {D' : Space E'} {T : Space F} {T' : Space F'}
variable {U : Space G} {U' : Space G'}
variable {A : Axis E E'} {B : Axis F F'}


def Axis.prod (A : Axis E E') (B : Axis F F') : Axis (E × F) (E' × F') :=
  ⟨A.coord.prodMap B.coord,fun n => (A.term n).prodMap (B.term n)⟩


theorem Space.rapid.fst {x : Grid → E × F} (h : (D.prod T).rapid x) :
    D.rapid (fun p => (x p).1) := by
  let _ := D.real
  let _ := D.metric
  let _ := T.real
  let _ := T.metric
  intro r hr he
  exact (continuous_fst.tendsto (0 : E × F)).comp (h r hr he)

theorem Axis.diff_fst (x : Grid → E × F) :
    A.diff (fun p => (x p).1) = fun p => ((A.prod B).diff x p).1 := by
  funext p
  simp only [Axis.diff,prev]
  split <;> rfl

theorem Eval.fst {x : Grid → E × F} {y : ℕ → E' × F'}
    (h : Eval (D'.prod T') (A.prod B) x y) :
    Eval D' A (fun p => (x p).1) (fun i => (y i).1) := by
  let _ := D'.metric
  let _ := T'.metric
  intro i
  exact (h i).map (AddMonoidHom.fst E' F') continuous_fst


theorem Space.rapid.snd {x : Grid → E × F} (h : (D.prod T).rapid x) :
    T.rapid (fun p => (x p).2) := by
  let _ := D.real
  let _ := D.metric
  let _ := T.real
  let _ := T.metric
  intro r hr he
  exact (continuous_snd.tendsto (0 : E × F)).comp (h r hr he)

theorem Axis.diff_snd (x : Grid → E × F) :
    B.diff (fun p => (x p).2) = fun p => ((A.prod B).diff x p).2 := by
  funext p
  simp only [Axis.diff,prev]
  split <;> rfl

theorem Eval.snd {x : Grid → E × F} {y : ℕ → E' × F'}
    (h : Eval (D'.prod T') (A.prod B) x y) :
    Eval T' B (fun p => (x p).2) (fun i => (y i).2) := by
  let _ := D'.metric
  let _ := T'.metric
  intro i
  exact (h i).map (AddMonoidHom.snd E' F') continuous_snd

theorem Eval.prod {x : Grid → E × F} {y : ℕ → E' × F'}
    (h : Eval D' A (fun p => (x p).1) (fun i => (y i).1))
    (k : Eval T' B (fun p => (x p).2) (fun i => (y i).2)) :
    Eval (D'.prod T') (A.prod B) x y := by
  let _ := D'.metric
  let _ := T'.metric
  intro i
  exact (h i).prodMk (k i)

theorem Graph.prod (h : Graph D D' A) (k : Graph T T' B) :
    Graph (D.prod T) (D'.prod T') (A.prod B) where
  onto y hy := by
    let _ := D'.metric
    let _ := T'.metric
    obtain ⟨x,hx,he⟩ := h.onto (fun i => (y i).1) ((continuous_fst.tendsto (0 : E' × F')).comp hy)
    obtain ⟨z,hz,hf⟩ := k.onto (fun i => (y i).2) ((continuous_snd.tendsto (0 : E' × F')).comp hy)
    exact ⟨_,hx.prod hz,Eval.prod he hf⟩
  kernel x hx he := by
    obtain ⟨y,hy,ey⟩ := h.kernel _ hx.fst he.fst
    obtain ⟨z,hz,ez⟩ := k.kernel _ hx.snd he.snd
    let v := fun p => (y p,z p)
    exact ⟨v,hy.prod hz,funext fun p => Prod.ext
      (congrFun (ey.trans (Axis.diff_fst (B := B) v)) p)
      (congrFun (ez.trans (Axis.diff_snd (A := A) v)) p)⟩
  vanishes x hx := by
    apply Eval.prod
    · rw [← Axis.diff_fst]
      exact h.vanishes _ hx.fst
    · rw [← Axis.diff_snd]
      exact k.vanishes _ hx.snd
  growth x hx := by
    have a := h.growth _ hx.fst
    have b := k.growth _ hx.snd
    rw [Axis.diff_fst (B := B)] at a
    rw [Axis.diff_snd (A := A)] at b
    exact a.prod b
  injective x hx e := by
    have a := h.injective _ hx.fst (by rw [Axis.diff_fst (B := B),e]; rfl)
    have b := k.injective _ hx.snd (by rw [Axis.diff_snd (A := A),e]; rfl)
    exact funext fun p => Prod.ext (congrFun a p) (congrFun b p)

variable {I : Type} [Fintype I]

def Axis.pi (A : Axis E E') (I : Type) : Axis (I → E) (I → E') :=
  ⟨A.coord.compLeft I,fun n => (A.term n).compLeft I⟩

theorem Space.rapid.apply {x : Grid → I → E} (h : (D.pi I).rapid x) (i : I) :
    D.rapid (fun p => x p i) := by
  let _ := D.real
  let _ := D.metric
  intro r hr he
  exact ((continuous_apply i).tendsto (0 : I → E)).comp (h r hr he)

omit [Fintype I] in
theorem Axis.diff_pi (x : Grid → I → E) (i : I) :
    A.diff (fun p => x p i) = fun p => (A.pi I).diff x p i := by
  funext p
  simp only [Axis.diff,prev]
  split <;> rfl

theorem eval_pi {x : Grid → I → E} {y : ℕ → I → E'} :
    Eval (D'.pi I) (A.pi I) x y ↔ ∀ j, Eval D' A (fun p => x p j) (fun i => y i j) := by
  let _ := D'.metric
  constructor
  · intro h j i
    exact (h i).map (Pi.evalAddMonoidHom _ j) (continuous_apply j)
  · intro h i
    change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, (A.pi I).term n (x (i,n))) atTop (𝓝 (y i))
    apply tendsto_pi_nhds.mpr
    intro j
    simp only [Finset.sum_apply]
    exact h j i

theorem Graph.pi (h : Graph D D' A) (I : Type) [Fintype I] :
    Graph (D.pi I) (D'.pi I) (A.pi I) where
  onto y hy := by
    let _ := D'.metric
    choose v hv he using fun j : I => h.onto (fun i => y i j)
      (((continuous_apply j).tendsto (0 : I → E')).comp hy)
    exact ⟨fun p j => v j p,Space.rapid.pi hv,eval_pi.mpr he⟩
  kernel x hx he := by
    choose y hy ey using fun j : I => h.kernel _ (hx.apply j) (eval_pi.mp he j)
    let v := fun p j => y j p
    exact ⟨v,Space.rapid.pi hy,funext fun p => funext fun i =>
      congrFun ((ey i).trans (Axis.diff_pi v i)) p⟩
  vanishes x hx := by
    apply eval_pi.mpr
    intro i
    rw [← Axis.diff_pi]
    exact h.vanishes _ (hx.apply i)
  growth x hx := by
    apply Space.rapid.pi
    intro i
    rw [← Axis.diff_pi]
    exact h.growth _ (hx.apply i)
  injective x hx e := by
    have a (i : I) := h.injective _ (hx.apply i) (by rw [Axis.diff_pi,e]; rfl)
    exact funext fun p => funext fun i => congrFun (a i) p

end Oka.Grauert.Cut
