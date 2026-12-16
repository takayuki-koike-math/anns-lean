module

public import Oka.CutDescent

/-! Graph exactness passes to a quotient when null errors on the cut can be interpolated by power series in the kernel upstairs. -/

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


theorem graph_correct (a : Arrow D T A B f)
    (sq : Compatible A B f f') (hc : D'.cont T' f') (hs : Function.Surjective f)
    (tot : Total D D' A)
    (ker : ∀ x, D.rapid x → Eval D' A x 0 → ∃ v, D.rapid v ∧ x = A.diff v)
    (van : ∀ x, D.rapid x → Eval D' A (A.diff x) 0)
    (gr : ∀ x, D.rapid x → D.rapid (A.diff x))
    (inj : ∀ x, B.diff x = 0 → x = 0)
    (onto : ∀ y, T'.zero y → ∃ x z, D.rapid x ∧ Eval D' A x z ∧ ∀ i, f' (z i) = y i)
    (corr : ∀ z, D'.zero z → (∀ i, f' (z i) = 0) →
      ∃ b, D.rapid b ∧ Eval D' A b z ∧ ∀ p, f (b p) = 0) :
    Graph T T' B ∧ Total T T' B := by
  have lift (y) (hy : T.rapid y) : ∃ x, D.rapid x ∧ y = fun p => f (x p) := by
    obtain ⟨x,hx,e⟩ := Space.lift_rapid a.cont a.linear hs hy
    exact ⟨x,hx,(funext e).symm⟩
  refine ⟨⟨?_,?_,?_,?_,fun x _ => inj x⟩,?_⟩
  · intro y hy
    obtain ⟨x,z,hx,hz,he⟩ := onto y hy
    exact ⟨_,hx.map a.cont a.linear,(funext he) ▸ (hz.map hc sq.term)⟩
  · intro y hy he
    obtain ⟨x,hx,rfl⟩ := lift y hy
    obtain ⟨z,hz,ev⟩ := tot x hx
    have e : (fun i => f' (z i)) = 0 := (ev.map hc sq.term).unique he
    obtain ⟨b,hb,eb,h⟩ := corr z hz (congrFun e)
    obtain ⟨v,hv,eq⟩ := ker _ (hx.sub hb) (by simpa only [sub_self] using ev.sub eb)
    refine ⟨_,hv.map a.cont a.linear,?_⟩
    rw [← a.diff,← eq]
    simp only [map_sub,h,sub_zero]
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := lift y hy
    rw [← a.diff]
    simpa only [Pi.zero_apply,map_zero,Pi.zero_def] using (van _ hx).map hc sq.term
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := lift y hy
    rw [← a.diff]
    exact (gr _ hx).map a.cont a.linear
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := lift y hy
    obtain ⟨z,hz,ev⟩ := tot x hx
    let _ := D'.metric
    let _ := T'.metric
    refine ⟨_,?_,ev.map hc sq.term⟩
    simpa only [Space.zero,Function.comp_def,map_zero] using ((show Continuous f' from hc).tendsto 0).comp hz

end Oka.Grauert.Cut
