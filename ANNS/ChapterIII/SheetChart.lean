module

public import ANNS.ChapterIII.FiniteHolomorphicMap
public import ANNS.ChapterIII.OpenRegularity

/-! # ANNS III.2.42. The individual open sheets of a covering, compatible with shrinking -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace Ramification

structure ChartOver (F : X → Y) (U : Opens Y) (I : Type) [TopologicalSpace I] where
  open_pre : IsOpen (F ⁻¹' U)
  e : (F ⁻¹' (U : Set Y)) ≃ₜ U × I
  proj : ∀ p, (e p).1.val = F p

namespace ChartOver

variable {I : Type} [TopologicalSpace I] {U V : Opens Y} (a : ChartOver F U I)

def branch (i : I) (u : U) : X := (a.e.symm (u,i)).val

theorem right (i : I) (u : U) : F (a.branch i u) = u.val := by
  rw [branch,← a.proj,a.e.apply_symm_apply]

theorem injective (i : I) : Function.Injective (a.branch i) :=
  fun _ _ h ↦ Subtype.ext ((a.right i _).symm.trans ((congrArg F h).trans (a.right i _)))

theorem unique {i j : I} {u v : U} (h : a.branch i u = a.branch j v) : i = j :=
  congrArg Prod.snd (a.e.symm.injective (Subtype.ext h))

theorem continuous (i : I) : Continuous (a.branch i) :=
  continuous_subtypeVal.comp (a.e.symm.continuous.comp (continuous_id.prodMk continuous_const))

theorem open_map [DiscreteTopology I] (i : I) : IsOpenMap (a.branch i) := by
  have g : IsOpenMap (fun u : U ↦ (u,i)) := by
    intro S hS
    have he : (fun u : U ↦ (u,i)) '' S = S ×ˢ ({i} : Set I) := by
      ext ⟨p,j⟩
      constructor
      · rintro ⟨v,hv,e⟩
        cases e
        exact ⟨hv,rfl⟩
      rintro ⟨hp,rfl⟩
      exact ⟨p,hp,rfl⟩
    rw [he]
    exact hS.prod (isOpen_discrete _)
  exact a.open_pre.isOpenMap_subtypeVal.comp (a.e.symm.isOpenMap.comp g)

def restrict (hv : V ≤ U) (i : I) (v : V) := a.branch i ⟨v.val,hv v.property⟩

theorem restrict_right (hv : V ≤ U) (i : I) (v : V) :
    F (a.restrict hv i v) = v.val := a.right i _

theorem restrict_continuous (hv : V ≤ U) (i : I) :
    Continuous (a.restrict hv i) :=
  (a.continuous i).comp (continuous_inclusion hv)

def sheet [DiscreteTopology I] (hv : V ≤ U) (i : I) : Opens X :=
  ⟨Set.range (a.restrict hv i),by
    have ho := (a.open_map i).comp (V.isOpen.isOpenMap_inclusion (t := (U : Set Y)) hv)
    exact ho.isOpen_range⟩

end ChartOver

end Ramification

end Atlas

end ANNS.ChapterIII.ComplexGeometry
