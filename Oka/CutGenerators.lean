module

public import Oka.CutTotal

/-! Cartan B for finite generators and their relations on any smaller Stein open. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer SiteSections
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {M : SheafOfModules.{0} A.R}
variable {U V W L D : Opens X} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {g : I → Sec M U} {t : J → Row A.R I V} {i : V ≤ U}



def Relations (g : I → Sec M U) (i : V ≤ U) (t : J → Row A.R I V) : Prop :=
  (∀ j, lin g i (t j) = 0) ∧ ∀ (W : Opens X) (k : W ≤ V) (a : Row A.R I W),
    lin g (k.trans i) a = 0 → ∀ p ∈ W, ∃ (T : Opens X) (l : T ≤ W), p ∈ T ∧
      ∃ b, mix t (l.trans k) b = cut l a

theorem relations_near (h : Coherent A.R M) (g : I → Sec M U) (p : X) (hp : p ∈ U) :
    ∃ (V : Opens X) (i : V ≤ U), p ∈ V ∧ ∃ (J : Type) (_ : Fintype J)
      (t : J → Row A.R I V), Relations g i t := by
  obtain ⟨V,i,hv,J,fJ,t,ht,he⟩ := solved _ _ h g p hp
  refine ⟨V,i,hv,J,fJ,t,ht,?_⟩
  intro W k a ha q hq
  obtain ⟨T,l,hq,b,hb⟩ := he W k a ha q hq
  exact ⟨T,l,hq,b,funext hb⟩

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem span_solve (H : SteinOpen A W) (h : Coherent A.R M)
    {s : I → Sec M U} (gen : Spans M s) (j : W ≤ U) (x : Sec M W) :
    ∃ a, lin s j a = x := by
  let _ : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  let N := Open.restrict W M
  let t (i : I) := (Open.sec W M ⊤).symm (rst M ((Open.up_le W).trans j) (s i))
  have ht : GeneratesOn (A := onOpen A W) N ⊤ t := by
    intro V k y p hp
    obtain ⟨T,l,ht,b,hb⟩ := gen ((Open.up_le W).trans j) (Open.sec W M V y)
      p.val ((Open.up_mem W p).mpr hp)
    refine ⟨Open.down W T,Open.lift W l,ht,fun i => ρ A.R (Open.cut W T) (b i),?_⟩
    apply (Open.sec W M _).injective
    rw [map_sum]
    change (∑ i, ρ A.R (Open.cut W T) (b i) •
      rst M (Open.up_mono W le_top) (rst M ((Open.up_le W).trans j) (s i))) =
        rst M (Open.up_mono W (Open.lift W l)) (Open.sec W M V y)
    have e := congrArg (rst M (Open.cut W T)) hb
    rw [rst_sum,rst_rst] at e
    refine Eq.trans ?_ e
    apply Finset.sum_congr rfl
    intro i _
    rw [rst_smul,rst_rst,rst_rst]
  obtain ⟨a,ha⟩ := Presentation.solve H (Open.coherent W h) ht
    ((Open.sec W M ⊤).symm (rst M (Open.up_le W) x))
  have e : lin s ((Open.up_le W).trans j) (show Row A.R I (Open.up W ⊤) from a) =
      rst M (Open.up_le W) x := by
    simp only [lin,rst_id] at ha
    have he := congrArg (Open.sec W M ⊤) ha
    rw [map_sum] at he
    exact he
  have he := congrArg (rst M (Open.up_top W)) e
  rw [lin_cut,rst_rst,rst_id] at he
  exact ⟨_,he⟩


theorem Relations.solve (h : Coherent A.R M) (r : Relations g i t)
    (H : SteinOpen A W) (k : W ≤ V) (a : Row A.R I W)
    (ha : lin g (k.trans i) a = 0) : ∃ b, mix t k b = a := by
  let _ : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  let N := Open.restrict W M
  let u := (Open.up_le W (Y := ⊤)).trans k
  let G (l : I) : Sec N ⊤ := rst M (u.trans i) (g l)
  let f := Presentation.project G
  have hf (Z : Opens W) (b : Row A.R I (Open.up W Z)) :
      action f Z b = lin g (((Open.up_le W).trans k).trans i) b := by
    change lin G le_top _ = _
    simp only [lin,G]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun y => b j • y) (rst_rst M (Open.up_mono W le_top) (u.trans i) (g j))
  have ht (j : J) : action f ⊤ (cut (R := A.R) u (t j)) = 0 := by
    rw [hf,← lin_cut g i (t j) u,r.1,rst_zero]
  choose b hb using fun j => exists_kernelSection f ⊤ (cut (R := A.R) u (t j)) (ht j)
  have gen : GeneratesOn (A := onOpen A W) (kernel f) ⊤ b := by
    intro Z _ x p hp
    let v := (Open.up_le W (Y := Z)).trans k
    let y : Row A.R I (Open.up W Z) := kernelInclusion f Z x
    have hy : lin g (v.trans i) y = 0 := by
      rw [← hf]; exact kernelInclusion_condition f Z x
    obtain ⟨T,l,ht,c,hc⟩ := r.2 _ v _ hy _ ((Open.up_mem W p).mpr hp)
    refine ⟨Open.down W T,Open.lift W l,ht,cut (R := A.R) (Open.cut W T) c,?_⟩
    apply kernelInclusion_injective f _
    change action (kernel.ι f) _ (lin b le_top (cut (R := A.R) (Open.cut W T) c)) =
      action (kernel.ι f) _ (rst _ (Open.lift W l) x)
    rw [lin_act,action_res]
    change lin (fun j => kernelInclusion f ⊤ (b j)) _ _ = _
    simp only [hb]
    change (∑ j, ρ A.R (Open.cut W T) (c j) • cut (Open.up_mono W le_top) (cut u (t j))) =
      cut (Open.up_mono W (Open.lift W l)) y
    have e := congrArg (cut (Open.cut W T)) hc
    rw [mix_cut,cut_cut] at e
    funext d
    simpa only [mix,cut_cut,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun e d
  have ha' : action f ⊤ (cut (R := A.R) (Open.up_le W) a) = 0 := by
    rw [hf,← lin_cut g (k.trans i) a (Open.up_le W),ha,rst_zero]
  obtain ⟨x,hx⟩ := exists_kernelSection f ⊤ _ ha'
  obtain ⟨z,hz⟩ := Presentation.solve H
    (Presentation.relations G (Open.coherent W h) (IsStein.structure_coherent H)) gen x
  have he := congrArg (action (kernel.ι f) ⊤) hz
  rw [lin_act] at he
  change lin (fun j => kernelInclusion f ⊤ (b j)) _ _ = kernelInclusion f ⊤ x at he
  simp only [hb,hx,lin,rst_id] at he
  have e : mix t u z = cut (Open.up_le W) a := by
    funext l
    have e := congrFun (show (∑ j, (show Row A.R J (Open.up W ⊤) from z) j • cut u (t j)) = cut (Open.up_le W) a from he) l
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at e
    exact e
  have e' := congrArg (cut (Open.up_top W)) e
  rw [mix_cut,cut_cut,cut_id] at e'
  exact ⟨_,e'⟩

end Oka.Grauert.Cut
