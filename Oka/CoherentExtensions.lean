module

public import Oka.CoherentMaps

/-! Extensions of coherent modules over a ringed space. Finite generators and their relations are lifted on neighbourhoods. -/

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
open Stein.Thickening
variable {C : ShortComplex (SheafOfModules.{0} R)}


theorem extension_finite (e : C.ShortExact) (a : C.X₁.IsFiniteType) (b : C.X₃.IsFiniteType) :
    C.X₂.IsFiniteType := by
  apply finite_of
  intro p
  obtain ⟨U,hu,I,fI,s,hs⟩ := generating a p
  obtain ⟨V,hv,J,fJ,t,ht⟩ := generating b p
  choose W j hw x hx using fun l => epi_lifts C.g e.epi_g V (t l) p hv
  obtain ⟨Z,i,hz,k⟩ := refine_all hv hw
  let D := U ⊓ Z
  let r : D ≤ U := inf_le_left
  let l : D ≤ Z := inf_le_right
  let g (o : J) := rst C.X₂ (l.trans (k o)) (x o)
  have h (o) : action C.g D (g o) = rst C.X₃ (l.trans i) (t o) := by
    unfold g
    rw [action_res,hx,rst_rst]
  refine ⟨D,⟨hu,hz⟩,I ⊕ J,inferInstance,Sum.elim (fun o =>
    action C.f D (rst C.X₁ r (s o))) g,?_⟩
  intro A m v y hy
  obtain ⟨B,d,hB,c,hc⟩ := ht.expand (m.trans (l.trans i)) (action C.g _ v) y hy
  let w := lin g (d.trans m) c
  have hw : action C.g B (rst C.X₂ d v - w) = 0 := by
    unfold w
    rw [map_sub,action_res,lin_act,sub_eq_zero]
    simpa only [lin,h,rst_rst] using hc.symm
  obtain ⟨P,u,hP,v',hv'⟩ := (Transfer.exact_iff C).mp e.exact _ _ hw y hB
  obtain ⟨Q,z,hQ,b',hb'⟩ := hs.expand ((u.trans (d.trans m)).trans r) v' y hP
  refine ⟨Q,z.trans (u.trans d),hQ,(Submodule.mem_span_range_iff_exists_fun _).mpr
    ⟨Sum.elim b' (cut (z.trans u) c),?_⟩⟩
  have eg := congrArg (action C.f Q) hb'
  have es : rst C.X₂ (z.trans u) (rst C.X₂ d v - w) =
      rst C.X₂ (z.trans u) (rst C.X₂ d v) - rst C.X₂ (z.trans u) w :=
    map_sub (C.X₂.val.map (homOfLE (z.trans u)).op).hom _ _
  rw [map_sum,action_res,hv',rst_rst,es,rst_rst] at eg
  unfold w at eg
  rw [lin_cut] at eg
  rw [Fintype.sum_sum_type]
  simp only [map_smul] at eg
  refine Eq.trans ?_ (eq_sub_iff_add_eq.mp eg)
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change b' j • rst C.X₂ _ (action C.f D (rst C.X₁ r (s j))) = _
  rw [← action_res C.f,rst_rst]

theorem extension_relations [Fintype I] (e : C.ShortExact)
    (a : Coherent R C.X₁) (b : Coherent R C.X₃)
    (s : I → Sec C.X₂ U) (hp : p ∈ U) :
    Solved R U p I (fun i => Equation C.X₂ s i) := by
  obtain ⟨V,i,hv,J,fJ,G,hG,gen⟩ := solved _ U b (fun l => action C.g _ (s l)) p hp
  choose W j hw t ht using fun l => (Transfer.exact_iff C).mp e.exact V (lin s i (G l))
    (by rw [lin_act]; exact hG l) p hv
  obtain ⟨Z,r,hz,k⟩ := refine_all hv hw
  let u (l : J) := rst C.X₁ (k l) (t l)
  have he {T : Opens Y} (m : T ≤ Z) (v : Row R J T) :
      action C.f T (lin u m v) = lin s (m.trans (r.trans i)) (mix G (m.trans r) v) := by
    rw [lin_act,lin_mix G s i (m.trans r)]
    have hh (l : J) : action C.f Z (u l) = rst C.X₂ r (lin s i (G l)) := by
      unfold u
      rw [action_res C.f,ht,rst_rst]
    simp only [lin,hh,rst_rst]
  obtain ⟨A,o,hA,K,fK,L,hL,gen'⟩ := solved _ Z a u p hz
  refine ⟨A,o.trans (r.trans i),hA,K,fK,fun l => mix G (o.trans r) (L l),?_,?_⟩
  · intro l
    change lin _ _ _ = _
    rw [← he o,show lin u o (L l) = 0 from hL l,map_zero]
  intro B m v h x hx
  have ha : Equation C.X₃ (fun l => action C.g _ (s l)) ((m.trans (o.trans r)).trans i) v := by
    change lin _ _ _ = _
    rw [← lin_act,show lin s _ v = 0 from h,map_zero]
  obtain ⟨T,d,hT,c,hc⟩ := gen _ (m.trans (o.trans r)) v ha x hx
  have eg : mix G (d.trans (m.trans (o.trans r))) c = cut d v := funext hc
  have hh : Equation C.X₁ u ((d.trans m).trans o) c := by
    apply Cech.inj e.mono_f
    change action C.f _ (lin u ((d.trans m).trans o) c) = _
    rw [he,eg,← lin_cut s (m.trans (o.trans (r.trans i))),show lin s _ v = 0 from h,rst_zero,map_zero]
  obtain ⟨P,z,hP,w,hw⟩ := gen' _ (d.trans m) c hh x hT
  have ew : mix L (z.trans (d.trans m)) w = cut z c := funext hw
  refine ⟨P,z.trans d,hP,w,?_⟩
  suffices mix (fun l => mix G (o.trans r) (L l)) (z.trans (d.trans m)) w =
      cut (z.trans d) v from fun l => congrFun this l
  rw [← mix_mix L G (o.trans r),ew,← mix_cut G (d.trans (m.trans (o.trans r))),eg,cut_cut]

theorem coherent_extension (e : C.ShortExact)
    (a : Coherent R C.X₁) (b : Coherent R C.X₃) : Coherent R C.X₂ := by
  refine ⟨extension_finite e a.1 b.1,?_⟩
  intro U n φ
  exact kernel_of_solved _ _ φ (fun _ hp => extension_relations e a b _ hp)

end Oka.Grauert
