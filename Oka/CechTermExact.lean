module

public import Oka.CechGerms

/-! Exactness on Čech terms in positive columns, using Cartan B on each Stein intersection. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AtPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
open Cech SiteSections
variable {M N L : SheafOfModules.{0} A.R}
variable (g : Map A B f) (C : PairCover A f p) {n q : ℕ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]


theorem epi_sections (a : M ⟶ N) [Epi a] (h : Coherent A.R M) (k : Coherent A.R N)
    {D : Opens X} (hd : SteinOpen A D) : Function.Surjective (action a D) := by
  let E := ShortComplex.mk (kernel.ι a) a (kernel.condition a)
  have he : E.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel a) (inferInstanceAs (Mono (kernel.ι a)))
      (inferInstanceAs (Epi a))
  have ha := hd.acyclic (kernel_coherent a h k) 1 (by decide)
  have ht := Cartan.lift_of_vanish (Open.shortExact D (under_exact he)) ha
  change Function.Surjective (action a (Open.up D ⊤)) at ht
  rwa [show Open.up D ⊤ = D from le_antisymm (Open.up_le D) (Open.up_top D)] at ht

theorem send_onto (b : Atlas B) (a : M ⟶ N) [Epi a] (h : Coherent A.R M)
    (k : Coherent A.R N) (n : ℕ) : Function.Surjective (send g C a (n+1)) := by
  intro x
  obtain ⟨U,_,hu,s,rfl⟩ := repr x C.mem
  obtain ⟨V,i,hv,H⟩ := b p U hu
  let y : Co N C.large (pre f V) C.s.toList (n+1) :=
    rst (Term g C N (n+1)) i s
  have st (t : Pick C.s.toList (n+1)) : SteinOpen A (area C.large (pre f V) t) := by
    rw [area_eq]
    exact (finite_stein _ C.bigStein _ (indices_nonempty t)).graph g H
  choose w hw using fun t => epi_sections a h k (st t) (y t)
  have he : action (arrow g C a (n+1)) V w = rst _ i s := funext hw
  exact ⟨germ _ hv w,by rw [send,morph_germ,he,at_res]⟩

section
omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]

theorem send_kernel (a : M ⟶ N) (x : Tm g C M n) (h : send g C a n x = 0) :
    ∃ y, send g C (kernel.ι a) n y = x := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr x C.mem
  rw [send,morph_germ] at h
  obtain ⟨V,hv,i,e⟩ := vanishes h
  rw [← action_res] at e
  let z : Co M C.large (pre f V) C.s.toList n := rst (Term g C M n) i s
  choose y hy using fun t => exists_kernelSection a _ (z t) (congrFun e t)
  have he : action (arrow g C (kernel.ι a) n) V y = rst _ i s := funext hy
  exact ⟨germ _ hv y,by rw [send,morph_germ,he,at_res]⟩

theorem send_mono (a : M ⟶ N) [Mono a] (n : ℕ) : Function.Injective (send g C a n) := by
  intro x y e
  obtain ⟨U,_,hu,s,rfl⟩ := repr x C.mem
  obtain ⟨V,i,hv,t,rfl⟩ := repr y hu
  rw [send,morph_germ,morph_germ] at e
  obtain ⟨W,hw,j,k,he⟩ := common e
  rw [← action_res,← action_res] at he
  have eq : rst _ j s = rst _ k t :=
    funext fun u => Cech.inj (inferInstanceAs (Mono a)) _ (congrFun he u)
  rw [← at_res j hw,← at_res k hw t,eq]

end

theorem send_exact (b : Atlas B) (a : M ⟶ N) (h : Coherent A.R M) (k : Coherent A.R N)
    (x : Tm g C N (n+1)) (hx : send g C (cokernel.π a) (n+1) x = 0) :
    ∃ y, send g C a (n+1) y = x := by
  let u := kernel.lift (cokernel.π a) a (cokernel.condition a)
  have he : Epi u :=
    (ShortComplex.exact_iff_epi_kernel_lift _).mp (ShortComplex.exact_cokernel a)
  obtain ⟨t,ht⟩ := send_kernel g C _ x hx
  obtain ⟨w,rfl⟩ := send_onto g C b u h (kernel_coherent _ k (cokernel_coherent a h.1 k)) n t
  rw [send_comp,show u ≫ kernel.ι (cokernel.π a) = a from kernel.lift_ι _ _ _] at ht
  exact ⟨w,ht⟩

end Oka.Grauert.AtPoint
