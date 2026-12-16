module

public import Oka.ThickScalars

/-! Lifting finite systems of relations from the reduction. Local generators of the reduction ideal are added in each coordinate. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Layers
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
open Stein Stein.Thickening
variable {B : Functions Y} (D : Thickening R B) {M : SheafOfModules.{0} B.R}


abbrev downRow (a : Row R I U) : Row B.R I U := fun j => D.map U (a j)

theorem down_cut (k : V ≤ U) (a : Row R I U) : downRow D (cut k a) = cut k (downRow D a) :=
  funext fun _ => D.map_res k _

theorem down_mix [Fintype I] (v : I → Row R J U) (k : V ≤ U) (a : Row R I V) :
    downRow D (mix v k a) = mix (fun l => downRow D (v l)) k (downRow D a) := by
  funext j
  simp only [mix,downRow,map_sum,map_mul,D.map_res]

theorem liftMatrix [Fintype I] [Fintype J] (G : I → Row B.R J U) (hp : p ∈ U) :
    ∃ (W : Opens Y) (i : W ≤ U), p ∈ W ∧ ∃ g : I → Row R J W,
      ∀ l, downRow D (g l) = cut i (G l) := by
  obtain ⟨W,i,hp,b,hb⟩ := D.lift_coeff (fun t : I × J => G t.1 t.2) hp
  exact ⟨W,i,hp,fun l j => b (l,j),fun l => funext fun j => hb (l,j)⟩

def diag (a : J → Coeff R U) (t : I × J) : Row R I U :=
  fun i => if t.1 = i then a t.2 else 0

theorem row_kernel (p : Y) (I : Type) [Fintype I] :
    ∃ (Z : Opens Y), p ∈ Z ∧ ∃ (K : Type) (_ : Fintype K) (t : K → Row R I Z),
      (∀ j, downRow D (t j) = 0) ∧ ∀ {V : Opens Y} (i : V ≤ Z) (a : Row R I V),
      downRow D a = 0 → ∀ x ∈ V, ∃ (W : Opens Y) (k : W ≤ V), x ∈ W ∧
        ∃ b, mix t (k.trans i) b = cut k a := by
  obtain ⟨Z,hp,J,fJ,g,hg,gen⟩ := D.finite p
  refine ⟨Z,hp,I × J,inferInstance,diag g,?_,?_⟩
  · intro j
    funext i
    by_cases h : j.1 = i
    · simpa only [downRow,diag,ite_eq_left h,Pi.zero_apply] using hg j.2
    · simp only [downRow,diag,ite_eq_right h,map_zero,Pi.zero_apply]
  intro V i a ha x hx
  choose W k hw c hc using fun j => gen i (a j) (congrFun ha j) x hx
  obtain ⟨T,m,ht,l⟩ := refine_all hx hw
  refine ⟨T,m,ht,fun t => ρ R (l t.1) (c t.1 t.2),?_⟩
  funext j
  have e := congrArg (ρ R (l j)) (hc j)
  simp only [map_sum,map_mul,Transfer.rr] at e
  rw [mix,Fintype.sum_prod_type,Finset.sum_eq_single j]
  · simpa [diag,cut] using e
  · intro t _ ht
    simp [diag,ht]
  · simp


theorem restriction_solved [Fintype I] (h : Coherent B.R M)
    (s : I → Sec M U) (hp : p ∈ U) :
    Solved R U p I (fun i => Equation ((forget D).obj M) s i) := by
  have eq {V : Opens Y} (i : V ≤ U) (a : Row R I V) :
      Equation ((forget D).obj M) s i a ↔ Equation M s i (downRow D a) := Iff.rfl
  obtain ⟨V,i,hv,J,fJ,G,hG,gen⟩ := solved _ U h s p hp
  obtain ⟨W,k,hw,g,hg⟩ := liftMatrix D G hv
  obtain ⟨Z,hz,K,fK,t,ht,ker⟩ := row_kernel D p I
  let A := W ⊓ Z
  let r : A ≤ W := inf_le_left
  let l : A ≤ Z := inf_le_right
  let a (j) := cut r (g j)
  let b (o) := cut l (t o)
  have ha (j) : downRow D (a j) = cut (r.trans k) (G j) := by
    unfold a
    rw [down_cut,hg,cut_cut]
  refine ⟨A,r.trans (k.trans i),⟨hw,hz⟩,J ⊕ K,inferInstance,Sum.elim a b,?_,?_⟩
  · intro j
    apply (eq _ _).mpr
    cases j with
    | inl j =>
      rw [Sum.elim_inl,ha]
      exact Equation.restrict _ (hG j) (r.trans k)
    | inr j =>
      rw [Sum.elim_inr,show b j = cut l (t j) from rfl,down_cut,ht]
      simp [Equation,cut]
  intro P j v h x hx
  obtain ⟨Q,z,hq,c,hc⟩ := gen P (j.trans (r.trans k)) _ ((eq _ _).mp h) x hx
  obtain ⟨F,m,hF,d,hd⟩ := D.lift_coeff c hq
  let w := m.trans z
  let y := cut w v - mix a (w.trans j) d
  have hy : downRow D y = 0 := by
    have he : downRow D d = cut m c := funext hd
    have hc' : mix G (z.trans (j.trans (r.trans k))) c = cut z (downRow D v) := funext hc
    have hf : downRow D y = downRow D (cut w v) - downRow D (mix a (w.trans j) d) :=
      funext fun _ => map_sub _ _ _
    rw [hf,down_cut,down_mix,he,funext ha,mix_res,← mix_cut G (z.trans (j.trans (r.trans k))),
      hc',cut_cut,sub_self]
  obtain ⟨Z',o,hZ,e,he⟩ := ker ((w.trans j).trans l) y hy x hF
  refine ⟨Z',o.trans w,hZ,Sum.elim (cut o d) e,?_⟩
  have hf : mix (Sum.elim a b) ((o.trans w).trans j) (Sum.elim (cut o d) e) =
      mix a ((o.trans w).trans j) (cut o d) + mix b ((o.trans w).trans j) e :=
    funext fun _ => Fintype.sum_sum_type _
  have hb : mix b ((o.trans w).trans j) e = cut o y :=
    (mix_res t l ((o.trans w).trans j) e).trans he
  have hy' : cut o y = cut (o.trans w) v - mix a ((o.trans w).trans j) (cut o d) := by
    rw [← mix_cut a (w.trans j),← cut_cut o w]
    exact funext fun _ => map_sub _ _ _
  rw [hb,hy',add_sub_cancel] at hf
  exact fun i => congrFun hf i

theorem restriction [T2Space Y] (h : Coherent B.R M) : Coherent R ((forget D).obj M) := by
  have a : (algebra D).IsFiniteType := finite_epi (unitMap D) (epi_unit D)
    (SiteSections.unit_isFiniteType R)
  refine ⟨push_finite (π D) finite_id a h.1,?_⟩
  intro U n φ
  exact kernel_of_solved _ _ φ (fun _ hp => restriction_solved D h _ hp)

end Oka.Grauert.Layers
