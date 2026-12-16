module

public import Oka.SteinFactorChange

/-! Global coordinates are a local condition on their values. Restriction and passage back to the ambient space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]
open Stein.Open
variable {J : Type} [Fintype J] {x : X}
variable {s : I → A.Global} {t : J → A.Global}


def restrict (A : Functions X) (U : Opens X) (s : I → A.Global) :
    I → (onOpen A U).Global := fun i => ρ A.R le_top (s i)

omit [Fintype I] in
theorem restrict_tuple (s : I → A.Global) (x : U) :
    (onOpen A U).tuple (restrict A U s) x = A.tuple s x.val :=
  funext fun i => A.res le_top ⟨x.val,up_top U x.property⟩ (s i)

theorem lift_coordinates {V : Opens U} (h : (onOpen A U).Coordinates (restrict A U s) V) :
    A.Coordinates s (up U V) := by
  have cov (x : X) (hx : x ∈ up U V) : ∃ y : U, y ∈ V ∧ y.val = x := hx
  constructor
  · intro x hx y hy e
    obtain ⟨x,hxx,rfl⟩ := cov x hx
    obtain ⟨y,hyy,rfl⟩ := cov y hy
    exact congrArg (fun z : U => z.val) (h.inj hxx hyy (by rw [restrict_tuple,restrict_tuple]; exact e))
  · intro x hx P hp
    obtain ⟨x,hxx,rfl⟩ := cov x hx
    rw [← restrict_tuple s x]
    filter_upwards [h.inverse x hxx (fun y => P y.val)
      ((continuous_subtypeVal.tendsto x).eventually hp)] with z hz y hy e
    obtain ⟨y,hyy,rfl⟩ := cov y hy
    exact hz y hyy ((restrict_tuple s y).trans e)
  · intro D i x hx
    obtain ⟨x,_,rfl⟩ := cov x (i hx)
    let j : down U D ≤ V := lift U i
    have eq : (onOpen A U).tuple (restrict A U s) '' (down U D : Set U) =
        A.tuple s '' (D : Set X) := by
      ext z
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.val,hy,(restrict_tuple s y).symm⟩
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨y,_,rfl⟩ := cov y (i hy)
        exact ⟨y,hy,restrict_tuple s y⟩
    rw [← eq,← restrict_tuple s x]
    exact h.image _ j _ hx
  · intro x hx D hd a
    obtain ⟨x,hxx,rfl⟩ := cov x hx
    obtain ⟨g,hg,eg⟩ := h.repr x hxx (down U D) hd (ρ A.R (Open.cut U D) a)
    rw [restrict_tuple] at hg
    refine ⟨g,hg,?_⟩
    rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x,eventually_map]
    filter_upwards [eg] with y hy hd'
    exact (A.res (Open.cut U D) ⟨y.val,(up_mem U y).mpr (show y ∈ down U D from hd')⟩ a).symm.trans
      ((hy hd').trans (congrArg g (restrict_tuple s y)))
end Oka.Grauert.SteinFactor
