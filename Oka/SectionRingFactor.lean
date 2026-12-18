module

public import Oka.SectionRingKernel
public import Oka.AnalyticSpaceImmersionIdeal
public import Oka.AnalyticSpaceSteinExtension

/-! A closed analytic subspace of a Stein space represents exactly the maps killing the global defining ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SectionRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticSpace SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {d n : ℕ}

variable {i : Y ⟶ Z}

theorem factor_iff (H : IsStein Z.A) (k : ClosedImmersion i) (g : X ⟶ Z) :
    (∃! f : X ⟶ Y, f ≫ i = g) ↔ kernel i ≤ kernel g := by
  constructor
  · rintro ⟨f,rfl,_⟩ s hs
    change map (f ≫ i) s = 0
    change map i s = 0 at hs
    rw [map_comp,AlgHom.comp_apply,hs,map_zero]
  intro h
  apply (k.criterion g).mpr
  intro x
  change ProperImage.equations i (g.base x) ≤ _
  rw [← image_ideal H i k.proper]
  exact (Ideal.map_mono (f := global Z.R (g.base x)) h).trans
    (Ideal.map_le_iff_le_comap.mpr fun s hs =>
      ProperImage.to_kernel g x ((IdealFamily.mem_sections s).mp
        (show s ∈ IdealFamily.sections (ProperImage.equations g) by rwa [← kernel_eq]) (g.base x)))

theorem factor (H : IsStein Z.A) (k : ClosedImmersion i)
    (a : Obj Y →ₐ[ℂ] Obj X) (g : X ⟶ Z) (e : map g = a.comp (map i)) :
    ∃! f : X ⟶ Y, map f = a ∧ f ≫ i = g := by
  have h : kernel i ≤ kernel g := by
    intro s hs
    change map g s = 0
    change map i s = 0 at hs
    rw [e,AlgHom.comp_apply,hs,map_zero]
  obtain ⟨f,u,l⟩ := (factor_iff H k g).mpr h
  refine ⟨f,⟨?_,u⟩,fun j hj => l j hj.2⟩
  ext s
  obtain ⟨r,rfl⟩ := (show Function.Surjective (map i) from k.extend H) s
  exact DFunLike.congr_fun ((map_comp f i).symm.trans (u.symm ▸ e)) r
end Oka.Grauert.AnalyticSpace.SectionRing
