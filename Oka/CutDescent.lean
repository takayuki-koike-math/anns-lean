module

public import Oka.CutProducts
public import Oka.CutResolution

/-! Descent of graph evaluation along a resolution. All lifts of null families are consequences of open mapping. -/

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


variable {A : Axis E E'} {B : Axis F F'} {C : Axis G G'}
variable {f : E →+ F} {f' : E' →+ F'} {g : F →+ G} {g' : F' →+ G'}



def Total (D : Space E) (D' : Space E') (A : Axis E E') :=
  ∀ x, D.rapid x → ∃ y, D'.zero y ∧ Eval D' A x y

theorem Total.pi (h : Total D D' A) (I : Type) [Fintype I] :
    Total (D.pi I) (D'.pi I) (A.pi I) := by
  intro x hx
  choose y hy he using fun j => h _ (hx.apply j)
  let _ := D'.metric
  exact ⟨fun i j => y j i,tendsto_pi_nhds.mpr hy,eval_pi.mpr he⟩

theorem Eval.unique {x : Grid → E} {y z : ℕ → E'}
    (h : Eval D' A x y) (k : Eval D' A x z) : y = z := by
  let _ := D'.metric
  exact funext fun i => (h i).unique (k i)

theorem Space.lift_zero (hc : D.cont T f) (hs : Function.Surjective f)
    {y : ℕ → F} (hy : T.zero y) :
    ∃ x, D.zero x ∧ ∀ i, f (x i) = y i := by
  let _ := D.metric
  let _ := D.separable
  let _ := D.iso
  let _ := D.complete
  let _ := T.metric
  let _ := T.complete
  let _ := T.iso
  exact Series.lift_null _ hs hc hy

structure ExactPair (D : Space E) (T : Space F) (U : Space G)
    (f : E →+ F) (g : F →+ G) : Prop where
  left : D.cont T f
  lin : D.linear T f
  right : T.cont U g
  rlin : T.linear U g
  sq : ∀ x, g (f x) = 0
  exact : ∀ y, g y = 0 → ∃ x, f x = y

theorem ExactPair.lift (h : ExactPair D T U f g) {y : ℕ → F}
    (hy : T.zero y) (he : ∀ i, g (y i) = 0) :
    ∃ x, D.zero x ∧ ∀ i, f (x i) = y i := by
  let _ := D.metric
  let _ := T.metric
  let _ := T.real
  let _ := T.iso
  let _ := T.complete
  let _ := U.metric
  let _ := U.real
  let b : F →L[ℝ] G := ⟨{ __ := g, map_smul' := h.rlin },h.right⟩
  let K := LinearMap.ker b.toLinearMap
  let a : E →+ K := f.codRestrict (K.toAddSubmonoid) h.sq
  have ha : Function.Surjective a := by
    intro v
    obtain ⟨x,hx⟩ := h.exact v.val v.property
    exact ⟨x,Subtype.ext hx⟩
  let _ : IsIsometricVAdd K K := ⟨fun a x y => isometry_add_left a.val x.val y.val⟩
  let _ : CompleteSpace K := b.isClosed_ker.isComplete.completeSpace_coe
  let _ := D.iso
  let _ := D.complete
  let _ := D.separable
  let z : ℕ → K := fun i => ⟨y i,he i⟩
  obtain ⟨x,hx,h'⟩ := Series.lift_null a ha ((show Continuous f from h.left).subtype_mk _)
    (y := z) (tendsto_subtype_rng.mpr hy)
  exact ⟨x,hx,fun i => congrArg Subtype.val (h' i)⟩

theorem ExactPair.rapid (h : ExactPair D T U f g) {y : Grid → F}
    (hy : T.rapid y) (he : ∀ p, g (y p) = 0) :
    ∃ x, D.rapid x ∧ ∀ p, f (x p) = y p :=
  Space.preimage h.left h.lin h.right h.rlin h.sq h.exact hy he

theorem Space.lift_rapid (hc : D.cont T f) (hl : D.linear T f) (hs : Function.Surjective f)
    {y : Grid → F} (hy : T.rapid y) :
    ∃ x, D.rapid x ∧ ∀ i, f (x i) = y i := by
  let _ := T.metric
  let _ := T.real
  exact Space.preimage (g := 0) (U := T) hc hl continuous_const
    (fun _ _ => (smul_zero _).symm) (fun _ => rfl) (fun y _ => hs y) hy (fun _ => rfl)

structure Compatible (A : Axis E E') (B : Axis F F') (f : E →+ F) (f' : E' →+ F') : Prop where
  coord : ∀ x, f (A.coord x) = B.coord (f x)
  term : ∀ n x, f' (A.term n x) = B.term n (f x)

theorem descend_kernel (h : Graph T T' B) (ha : Graph D D' A) (hb : Total T T' B)
    (e : ExactPair D T U f g) (e' : ExactPair D' T' U' f' g')
    (a : Compatible A B f f') (b : Compatible B C g g')
    {x : Grid → F} (hx : T.rapid x) (hz : Eval U' C (fun p => g (x p)) 0) :
    ∃ v, T.rapid v ∧ ∀ p, g (x p) = g (B.diff v p) := by
  obtain ⟨y,hy,he⟩ := hb x hx
  obtain ⟨z,hz',eq⟩ := e'.lift hy (fun i =>
    congrFun ((he.map e'.right b.term).unique hz) i)
  obtain ⟨u,hu,ev⟩ := ha.onto z hz'
  have ev' := ev.map e'.left a.term
  rw [show (fun i => f' (z i)) = y from funext eq] at ev'
  obtain ⟨v,hv,ee⟩ := h.kernel _ (hx.sub (hu.map e.left e.lin))
    (by simpa only [sub_self] using he.sub ev')
  refine ⟨v,hv,fun p => ?_⟩
  rw [← ee,map_sub,e.sq,sub_zero]


theorem descend_total (hb : Total T T' B) (a : Arrow T U B C g) (hg : Function.Surjective g)
    (hc : T'.cont U' g') (e : Compatible B C g g') :
    Total U U' C := by
  intro x hx
  obtain ⟨v,hv,he⟩ := Space.lift_rapid a.cont a.linear hg hx
  obtain ⟨w,hw,ev⟩ := hb v hv
  have h := ev.map hc e.term
  rw [show (fun p => g (v p)) = x from funext he] at h
  exact ⟨_,hw.map hc,h⟩

theorem graph_quotient (h : Graph T T' B) (ha : Graph D D' A) (hb : Total T T' B)
    (e : ExactPair D T U f g) (e' : ExactPair D' T' U' f' g')
    (a : Compatible A B f f') (b : Compatible B C g g')
    (hg : Function.Surjective g) (hg' : Function.Surjective g')
    (inj : ∀ x, U.rapid x → C.diff x = 0 → x = 0) :
    Graph U U' C := by
  have m : Arrow T U B C g := ⟨e.right,e.rlin,b.coord⟩
  refine ⟨?_,?_,?_,?_,inj⟩
  · intro y hy
    obtain ⟨z,hz,eq⟩ := Space.lift_zero e'.right hg' hy
    obtain ⟨x,hx,ev⟩ := h.onto z hz
    have ev' := ev.map e'.right b.term
    rw [show (fun i => g' (z i)) = y from funext eq] at ev'
    exact ⟨_,hx.map e.right e.rlin,ev'⟩
  · intro x hx he
    obtain ⟨u,hu,eq⟩ := Space.lift_rapid e.right e.rlin hg hx
    rw [← show (fun p => g (u p)) = x from funext eq] at he ⊢
    obtain ⟨v,hv,ev⟩ := descend_kernel h ha hb e e' a b hu he
    exact ⟨_,hv.map e.right e.rlin,(funext ev).trans (m.diff v)⟩
  · intro x hx
    obtain ⟨u,hu,eq⟩ := Space.lift_rapid e.right e.rlin hg hx
    have he := (h.vanishes u hu).map e'.right b.term
    simpa only [m.diff,eq,Pi.zero_apply,map_zero,Pi.zero_def] using he
  · intro x hx
    obtain ⟨u,hu,eq⟩ := Space.lift_rapid e.right e.rlin hg hx
    simpa only [m.diff,eq] using (h.growth u hu).map e.right e.rlin

variable {H H' : Type} [AddCommGroup H] [AddCommGroup H']
variable {V : Space H} {V' : Space H'} {P : Axis H H'}
variable {r : G →+ H} {r' : G' →+ H'}

/-- Three consecutive free terms suffice. No injectivity of a coordinate
on the quotient module, even at a single stalk, is assumed. -/
theorem graph_cokernel (ha : Graph D D' A) (hb : Graph T T' B) (hc : Graph U U' C)
    (tb : Total T T' B) (tc : Total U U' C)
    (e : ExactPair D T U f g) (e' : ExactPair D' T' U' f' g')
    (d : ExactPair T U V g r) (d' : ExactPair T' U' V' g' r')
    (a : Compatible A B f f') (b : Compatible B C g g') (c : Compatible C P r r')
    (hr : Function.Surjective r) (hr' : Function.Surjective r') : Graph V V' P := by
  apply graph_quotient hc hb tc d d' b c hr hr'
  intro x hx hz
  obtain ⟨u,hu,eq⟩ := Space.lift_rapid d.right d.rlin hr hx
  have m : Arrow U V C P r := ⟨d.right,d.rlin,c.coord⟩
  have n : Arrow T U B C g := ⟨e.right,e.rlin,b.coord⟩
  have hy := m.diff u
  rw [show (fun p => r (u p)) = x from funext eq,hz] at hy
  obtain ⟨w,hw,ew⟩ := d.rapid (hc.growth _ hu) (fun p => congrFun hy p)
  obtain ⟨v,hv,he⟩ := descend_kernel hb ha tb e e' a b hw
    (by rw [show (fun p => g (w p)) = C.diff u from funext ew]; exact hc.vanishes _ hu)
  have hdiff : C.diff u = C.diff (fun p => g (v p)) :=
    (funext ew).symm.trans ((funext he).trans (n.diff _))
  have hv' := hc.injective _ (hu.sub (hv.map e.right e.rlin)) (by
    funext p
    have hp := congrFun hdiff p
    simp only [Axis.diff,prev,map_sub] at hp ⊢
    split_ifs at hp ⊢ <;> simp only [Pi.zero_apply] <;> abel_nf at * <;> grind)
  funext p
  rw [← eq,sub_eq_zero.mp (congrFun hv' p),d.sq,Pi.zero_apply]

end Oka.Grauert.Cut
