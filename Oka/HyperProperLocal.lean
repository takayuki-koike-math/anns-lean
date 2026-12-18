module

public import Oka.HyperProperWindow

/-! Local boundedness for holomorphic maps proper only on the union of cohomological supports. Separation is needed per sheaf only. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 158000
universe w w'
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))
variable (p : (properFamily f).onLocal R K) (s : ∀ i, SeparatedOnSupport f (coh K i))
variable (t : ∀ i, Coherent R (coh K i))

include a b m p s t

theorem proper_upper {E : Set Y} (e : IsCompact E) :
    ∃ (V : Opens Y) (u : ℤ) (r : ℕ), E ⊆ V ∧ upperOn K u (pre f V) ∧
      upperOn ((direct σ).rightDerivedFunctorPlus.obj K) (u+r) V := by
  obtain ⟨Q,w,u,i⟩ := proper_near p e
  obtain ⟨P,r,v,k⟩ := a.window_bound b m K (each_proper p) s t u e
  have z : upperOn K u (pre f (Q ⊓ P)) :=
    fun n d => ZeroOn.mono (i n d) (pre_le f inf_le_left)
  refine ⟨Q ⊓ P,u,r,fun _ x => ⟨w x,v x⟩,z,local_upper K z ?_⟩
  exact fun j c q d => ZeroOn.mono (k j c q d.le) inf_le_right

theorem proper_local :
    b.coherentLocal ((direct σ).rightDerivedFunctorPlus.obj K) := by
  refine ⟨a.hyper_on_support b m K (each_proper p) s t,?_⟩
  intro y
  obtain ⟨V,u,r,i,_,k⟩ := a.proper_upper b m K p s t (isCompact_singleton (x := y))
  exact ⟨V,i (mem_singleton y),u+r,k⟩

theorem proper_image :
    totalSupport ((direct σ).rightDerivedFunctorPlus.obj K) ⊆ f '' totalSupport K ∧
    b.coherentLocal ((direct σ).rightDerivedFunctorPlus.obj K) :=
  ⟨image_support K (each_proper p),a.proper_local b m K p s t⟩
end Oka.Grauert.Ringed.IsComplexSpace
