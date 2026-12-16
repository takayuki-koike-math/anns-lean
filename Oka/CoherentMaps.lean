module

public import Oka.GrauertRelative

/-! Kernels and cokernels of maps of coherent analytic module sheaves from explicit local relations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}
open SiteSections Stein.Thickening
variable (a : M ⟶ N)


theorem finite_epi (ha : Epi a) (h : M.IsFiniteType) : N.IsFiniteType := by
  apply finite_of
  intro p
  obtain ⟨U,hu,I,fI,s,hs⟩ := generating h p
  refine ⟨U,hu,I,fI,fun j => action a U (s j),?_⟩
  intro V i x y hy
  obtain ⟨W,k,hw,t,ht⟩ := epi_lifts a ha V x y hy
  obtain ⟨T,l,hT,b,hb⟩ := hs.expand (k.trans i) t y hw
  refine ⟨T,l.trans k,hT,(Submodule.mem_span_range_iff_exists_fun _).mpr ⟨b,?_⟩⟩
  exact (lin_act a s _ b).symm.trans (by
    change action a T (∑ j, b j • rst M (l.trans (k.trans i)) (s j)) = _
    rw [hb,action_res,ht,rst_rst])

theorem kernel_coherent (h : Coherent R M) (k : Coherent R N) : Coherent R (kernel a) := by
  apply coherent_of_mono R (kernel.ι a) _ h
  apply finite_of
  intro p
  obtain ⟨U,hp,I,fI,s,hs⟩ := generating h.1 p
  obtain ⟨V,i,hv,J,fJ,g,hg,gen⟩ := solved _ _ k (fun j => action a U (s j)) p hp
  choose t ht using fun j => exists_kernelSection a V (lin s i (g j))
    (by rw [lin_act]; exact hg j)
  refine ⟨V,hv,J,fJ,t,?_⟩
  intro W l x y hy
  obtain ⟨T,m,hT,b,hb⟩ := hs.expand (l.trans i) (kernelInclusion a W x) y hy
  have he : Equation N (fun j => action a U (s j)) (m.trans (l.trans i)) b := by
    change lin _ _ b = _
    rw [← lin_act]
    unfold lin
    rw [hb,action_res,kernelInclusion_condition,rst_zero]
  obtain ⟨Q,u,hq,d,hd⟩ := gen T (m.trans l) b he y hT
  refine ⟨Q,u.trans m,hq,(Submodule.mem_span_range_iff_exists_fun _).mpr ⟨d,?_⟩⟩
  apply kernelInclusion_injective a Q
  change action (kernel.ι a) Q (lin t ((u.trans m).trans l) d) = _
  rw [lin_act]
  change lin (fun j => kernelInclusion a V (t j)) _ d =
    action (kernel.ι a) Q (rst _ _ _)
  simp only [ht]
  have eg : mix g (u.trans (m.trans l)) d = cut u b := funext hd
  rw [← lin_mix,eg,← lin_cut,action_res]
  change rst M u (∑ j, b j • rst M (m.trans (l.trans i)) (s j)) = _
  rw [hb,rst_rst]

theorem coker_exact {x : Sec N U} (h : action (cokernel.π a) U x = 0) : lifts a x :=
  (Transfer.exact_iff _).mp (ShortComplex.exact_cokernel a) U x h

theorem coker_lifts [Fintype I] (s : I → Sec (cokernel a) U) (hp : p ∈ U) :
    ∃ (W : Opens Y) (i : W ≤ U), p ∈ W ∧ ∃ t : I → Sec N W,
      ∀ j, action (cokernel.π a) W (t j) = rst _ i (s j) := by
  choose V k hv t ht using fun j => epi_lifts (cokernel.π a) inferInstance U (s j) p hp
  obtain ⟨W,i,hw,l⟩ := refine_all hp hv
  exact ⟨W,i,hw,fun j => rst N (l j) (t j),fun j => by rw [action_res,ht,rst_rst]⟩


theorem coker_relations [Fintype I] (h : M.IsFiniteType) (k : Coherent R N)
    (s : I → Sec (cokernel a) U) (hp : p ∈ U) :
    Solved R U p I (fun i => Equation (cokernel a) s i) := by
  obtain ⟨V,i,hv,t,ht⟩ := coker_lifts a s hp
  obtain ⟨Y,hy,J,fJ,u,hu⟩ := generating h p
  let Z := V ⊓ Y
  let j : Z ≤ V := inf_le_left
  let l : Z ≤ Y := inf_le_right
  let g : I ⊕ J → Sec N Z := Sum.elim (fun x => rst N j (t x))
    (fun x => action a Z (rst M l (u x)))
  have he (x) : action (cokernel.π a) Z (g (.inl x)) = rst _ (j.trans i) (s x) := by
    change action (cokernel.π a) Z (rst N j (t x)) = _
    rw [action_res,ht,rst_rst]
  have hz (x) : action (cokernel.π a) Z (g (.inr x)) = 0 :=
    action_null (cokernel.condition a) _
  obtain ⟨W,m,hw,L,fL,G,hG,gen⟩ := solved N Z k g p ⟨hv,hy⟩
  refine ⟨W,m.trans (j.trans i),hw,L,fL,fun x y => G x (.inl y),?_,?_⟩
  · intro x
    have e := congrArg (action (cokernel.π a) W) (hG x)
    change action (cokernel.π a) W (lin g m (G x)) = _ at e
    rw [lin_act,lin,Fintype.sum_sum_type] at e
    unfold Equation
    simpa only [he,hz,rst_zero,rst_rst,smul_zero,Finset.sum_const_zero,add_zero,map_zero] using e
  intro P o b hb x hx
  let v := lin (fun y => g (.inl y)) (o.trans m) b
  have hv' : action (cokernel.π a) P v = 0 := by
    unfold v
    rw [lin_act]
    simp only [lin,he,rst_rst]
    exact hb
  obtain ⟨T,r,hT,w,ew⟩ := coker_exact a hv' x hx
  obtain ⟨Q,k',hq,c,hc⟩ := hu.expand ((r.trans (o.trans m)).trans l) w x hT
  let f := k'.trans r
  let d : Row R (I ⊕ J) Q := Sum.elim (cut f b) (-c)
  have hd : Equation N g ((f.trans o).trans m) d := by
    have hc' := congrArg (action a Q) hc
    rw [action_res,ew,rst_rst] at hc'
    change action a Q (lin u ((f.trans (o.trans m)).trans l) c) = _ at hc'
    rw [lin_act] at hc'
    have e' : (∑ y, c y • rst N ((f.trans o).trans m) (g (.inr y))) = rst _ f v := by
      rw [← hc']
      apply Finset.sum_congr rfl
      intro y _
      change c y • rst N _ (action a Z (rst M l (u y))) = _
      rw [action_res,rst_rst]
    unfold Equation
    rw [Fintype.sum_sum_type]
    change lin (fun y => g (.inl y)) (f.trans (o.trans m)) (cut f b) +
      (∑ y, -c y • rst N ((f.trans o).trans m) (g (.inr y))) = 0
    rw [← lin_cut]
    simp only [neg_smul,Finset.sum_neg_distrib,e']
    exact add_neg_cancel _
  obtain ⟨F,e,hF,y,ey⟩ := gen Q (f.trans o) d hd x hq
  refine ⟨F,e.trans f,hF,y,fun z => ?_⟩
  simpa only [d,Sum.elim_inl,cut,Transfer.rr] using ey (.inl z)

theorem cokernel_coherent (h : M.IsFiniteType) (k : Coherent R N) :
    Coherent R (cokernel a) := by
  refine ⟨finite_epi (cokernel.π a) inferInstance k.1,?_⟩
  intro U n φ
  apply kernel_of_solved
  exact fun _ hp => coker_relations a h k _ hp

end Oka.Grauert
