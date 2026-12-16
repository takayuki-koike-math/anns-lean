module

public import Oka.SteinInside

/-! Uniform presentations on Stein subopens of a relatively compact open.
Relations are solved as equalities on whole intersections. -/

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


theorem near (H : SteinOpen A U) (h : Coherent A.R F) (i : closure (V : Set X) ⊆ U)
    (hv : IsCompact (closure (V : Set X))) :
    ∃ (I : Type) (_ : Fintype I) (s : I → Sec F V),
      ∀ {W : Opens X} (k : W ≤ V), SteinOpen A W → ∀ x : Sec F W, ∃ a, lin s k a = x := by
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  obtain ⟨I,fI,g,hg⟩ := compact_solve H (Open.coherent U h) (compact_down i hv)
  let j : V ≤ U := fun _ hx => i (subset_closure hx)
  let z (u : I) := Open.sec U F ⊤ (g u)
  refine ⟨I,fI,(fun u => rst F (j.trans (Open.up_top U)) (z u)),?_⟩
  intro W k hw x
  let l := k.trans j
  let D := Open.down U W
  obtain ⟨a,ha⟩ := hg D (fun _ hx => subset_closure (k hx)) (down_stein l hw)
    ((Open.sec U F D).symm (rst F (Open.cut U W) x))
  have he : lin z (Open.up_mono U (le_top (a := D))) a = rst F (Open.cut U W) x := by
    have h' := congrArg (Open.sec U F D) ha
    unfold lin at h'
    rw [map_sum] at h'
    exact h'
  have eq := congrArg (rst F (Open.down_le U l)) he
  rw [lin_cut,rst_rst,rst_id] at eq
  refine ⟨cut (R := A.R) (Open.down_le U l) a,?_⟩
  simpa only [lin,rst_rst] using eq

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem kernel_rows [Fintype I] [Fintype J] {s : I → Sec M ⊤}
    {g : J → Sec (kernel (project s)) ⊤}
    (hg : ∀ x : Sec (kernel (project s)) W, ∃ b, lin g le_top b = x)
    (a : Row R I W) :
    lin s le_top a = 0 ↔
      ∃ b, mix (fun j => kernelInclusion (project s) ⊤ (g j)) le_top b = a := by
  have eq (b : Row R J W) : kernelInclusion (project s) W (lin g le_top b) =
      mix (fun j => kernelInclusion (project s) ⊤ (g j)) le_top b := by
    change action (kernel.ι (project s)) W (lin g _ _) = _
    rw [lin_act]
    let r (j : J) : Row R I ⊤ := kernelInclusion (project s) ⊤ (g j)
    change (∑ j, b j • cut le_top (r j)) = _
    funext u
    rw [Finset.sum_apply]
    rfl
  constructor
  · intro ha
    obtain ⟨x,rfl⟩ := exists_kernelSection (project s) W a ha
    obtain ⟨b,rfl⟩ := hg x
    exact ⟨b,(eq _).symm⟩
  rintro ⟨b,rfl⟩
  rw [← eq]
  exact kernelInclusion_condition (project s) W (lin g le_top b)

theorem relations_near [Fintype I] (H : SteinOpen A U) (h : Coherent A.R F)
    (i : closure (V : Set X) ⊆ U)
    (hv : IsCompact (closure (V : Set X))) (s : I → Sec F U) :
    ∃ (J : Type) (_ : Fintype J) (r : J → Row A.R I V),
      ∀ {W : Opens X} (k : W ≤ V), SteinOpen A W → ∀ a : Row A.R I W,
        lin s (k.trans (show V ≤ U from fun _ hx => i (subset_closure hx))) a = 0 ↔
          ∃ b, mix r k b = a := by
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let t (u : I) := (Open.sec U F ⊤).symm (rst F (Open.up_le U) (s u))
  have hc := relations t (Open.coherent U h) (IsStein.structure_coherent H)
  obtain ⟨J,fJ,g,hg⟩ := compact_solve H hc (compact_down i hv)
  let j : V ≤ U := fun _ hx => i (subset_closure hx)
  let G (u : J) : Row A.R I (Open.up U ⊤) := kernelInclusion (project t) ⊤ (g u)
  let v := j.trans (Open.up_top U)
  refine ⟨J,fJ,fun u => cut v (G u),?_⟩
  intro W k hw a
  let l := k.trans j
  let D := Open.down U W
  let e := Open.cut U W
  let z := Open.down_le U l
  let a' : Row (Open.ring U A.R) I D := cut (R := A.R) e a
  have he := kernel_rows (s := t)
    (hg D (fun _ hx => subset_closure (k hx)) (down_stein l hw)) a'
  have eq : lin t (le_top (a := D)) a' = 0 ↔ lin s l a = 0 := by
    have ea : Open.sec U F D (lin t (le_top (a := D)) a') = rst F e (lin s l a) := by
      rw [lin_cut,lin,map_sum]
      change (∑ u, ρ A.R e (a u) • rst F (Open.up_mono U le_top)
        (rst F (Open.up_le U) (s u))) = _
      simp only [rst_rst,lin,cut]
      rfl
    rw [← (Open.sec U F D).map_eq_zero_iff,ea]
    exact ⟨fun h' => by simpa only [rst_zero,rst_rst,rst_id] using congrArg (rst F z) h',
      fun h' => by rw [h',rst_zero]⟩
  rw [← eq,he]
  change (∃ b, mix G (Open.up_mono U (le_top (a := D))) b = cut e a) ↔ _
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨cut z b,?_⟩
    have h' := congrArg (cut z) hb
    rw [mix_cut,cut_cut,cut_id] at h'
    funext u
    simpa only [mix,cut,Transfer.rr] using congrFun h' u
  · rintro ⟨b,hb⟩
    refine ⟨cut e b,?_⟩
    have h' := congrArg (cut e) hb
    rw [mix_cut] at h'
    funext u
    simpa only [mix,cut,Transfer.rr] using congrFun h' u

end Oka.Grauert.Presentation
