module

public import Oka.AnalyticSpaceMonoChart

/-! Unramified points are exactly the points of stalk surjectivity and local monomorphism. The locus is open. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticChart
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}

open OpenPart IsLocalRing

theorem unramified_of_onto {f : X ⟶ Y} (e : Function.Surjective (f.stalkMap x)) :
    UnramifiedAt f x := by
  intro s h
  obtain ⟨r,rfl⟩ := e s
  exact Ideal.mem_map_of_mem _ ((maximal_iff _ r).mpr
    ((f.residue x r).symm.trans ((maximal_iff x _).mp h)))

theorem MonoAt.onto {f : X ⟶ Y} (h : MonoAt f x) :
    Function.Surjective (f.stalkMap x) := by
  obtain ⟨U,t,V,j,k,g⟩ := h.chart
  let p : U := ⟨x,t⟩
  have a : Function.Surjective ((j ≫ inclusion V).stalkMap p) := by
    intro s
    obtain ⟨b,rfl⟩ := k.onto p s
    obtain ⟨c,rfl⟩ := ((immersion V).stalk _).surjective b
    exact ⟨c,comp_stalk j _ p c⟩
  rw [g] at a
  intro s
  obtain ⟨r,e⟩ := a ((inclusion U).stalkMap p s)
  exact ⟨r,((immersion U).stalk p).injective ((comp_stalk (inclusion U) f p r).symm.trans e)⟩

theorem unramified_iff_monoAt (f : X ⟶ Y) (x : X) :
    UnramifiedAt f x ↔ MonoAt f x :=
  ⟨UnramifiedAt.monoAt,fun h => unramified_of_onto h.onto⟩

theorem unramified_iff_onto (f : X ⟶ Y) (x : X) :
    UnramifiedAt f x ↔ Function.Surjective (f.stalkMap x) :=
  ⟨fun h => h.monoAt.onto,unramified_of_onto⟩

theorem open_unramified (f : X ⟶ Y) : IsOpen {x : X | UnramifiedAt f x} := by
  simp only [unramified_iff_monoAt]
  exact MonoAt.open_locus f

theorem mono_iff_unramified (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.base ∧ ∀ x, UnramifiedAt f x := by
  simp only [unramified_iff_monoAt]
  exact mono_iff_injective_monoAt f

theorem mono_iff_surjective (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.base ∧ ∀ x, Function.Surjective (f.stalkMap x) :=
  (mono_iff_unramified f).trans (and_congr Iff.rfl (forall_congr' (unramified_iff_onto f)))
end Oka.Grauert.AnalyticSpace
