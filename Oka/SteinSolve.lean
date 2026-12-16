module

public import Oka.SteinRows

/-! Cartan B lifts sections through finite generating families and Cartan A
supplies a finite list on all smaller Stein opens near a compact subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Presentation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf SiteSections Stein
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I J : Type} {U V W : Opens X} {A : Functions X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {F : SheafOfModules.{0} A.R}


theorem solve [Fintype I] (H : IsStein A) (h : Coherent A.R F)
    {s : I → Sec F ⊤} (gen : GeneratesOn F ⊤ s) (x : Sec F ⊤) :
    ∃ a, lin s le_rfl a = x := by
  let g := project s
  have hg : Epi g := by
    apply epi_of_lifts
    intro W y p hp
    obtain ⟨T,i,ht,b,hb⟩ := gen (W := W) le_top y p hp
    exact ⟨T,i,ht,b,hb⟩
  let L := ShortComplex.mk (kernel.ι g) g (kernel.condition g)
  have ex : L.ShortExact :=
    ShortComplex.ShortExact.mk' (L.exact_of_f_is_kernel (kernelIsKernel g))
      (inferInstanceAs (Mono (kernel.ι g))) hg
  exact Cartan.lift_of_vanish (under_exact ex)
    ((H.cartan (relations s h H.structure_coherent)).2 1 (by decide)) x

theorem solve_open [Fintype I] (H : SteinOpen A W) (h : Coherent A.R F)
    {s : I → Sec F ⊤} (gen : GeneratesOn F U s) (j : W ≤ U) (x : Sec F W) :
    ∃ a, lin s le_top a = x := by
  let _ : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  let N := Open.restrict W F
  let t (i : I) := (Open.sec W F ⊤).symm (rst F le_top (s i))
  have ht : GeneratesOn (A := onOpen A W) N ⊤ t := by
    intro V k y p hp
    obtain ⟨T,l,ht,b,hb⟩ := gen ((Open.up_le W).trans j) (Open.sec W F V y)
      p.val ((Open.up_mem W p).mpr hp)
    refine ⟨Open.down W T,Open.lift W l,ht,fun i => ρ A.R (Open.cut W T) (b i),?_⟩
    apply (Open.sec W F _).injective
    rw [map_sum]
    change (∑ i, ρ A.R (Open.cut W T) (b i) •
      rst F (Open.up_mono W le_top) (rst F le_top (s i))) =
        rst F (Open.up_mono W (Open.lift W l)) (Open.sec W F V y)
    have e := congrArg (rst F (Open.cut W T)) hb
    rw [rst_sum,rst_rst] at e
    refine Eq.trans ?_ e
    apply Finset.sum_congr rfl
    intro i _
    rw [rst_smul,rst_rst,rst_rst]
  obtain ⟨a,ha⟩ := solve H (Open.coherent W h) ht
    ((Open.sec W F ⊤).symm (rst F (Open.up_le W) x))
  have e : lin s le_top (show Row A.R I (Open.up W ⊤) from a) =
      rst F (Open.up_le W) x := by
    simp only [lin,rst_id] at ha
    have he := congrArg (Open.sec W F ⊤) ha
    rw [map_sum] at he
    exact he
  have he := congrArg (rst F (Open.up_top W)) e
  rw [lin_cut,rst_rst,rst_id] at he
  exact ⟨_,he⟩

theorem compact_solve (H : IsStein A) (h : Coherent A.R F)
    {K : Set X} (hK : IsCompact K) :
    ∃ (I : Type) (_ : Fintype I) (s : I → Sec F ⊤),
      ∀ W : Opens X, (W : Set X) ⊆ K → SteinOpen A W → ∀ x : Sec F W, ∃ a, lin s le_top a = x := by
  obtain ⟨I,fI,s,V,i,hV⟩ := H.compact_theoremA h hK
  exact ⟨I,fI,s,fun _ k hw => solve_open hw h hV (k.trans i)⟩

end Oka.Grauert.Presentation
