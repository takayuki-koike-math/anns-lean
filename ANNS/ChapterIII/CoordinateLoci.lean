module

public import ANNS.ChapterIII.PrismDiagonal
public import ANNS.ChapterIII.PrismProduct

/-! # Simultaneous triangulation for closed loci in finite powers

The allowed conditions are membership in designated subcomplexes and
equality between coordinates. Any closed set whose membership depends
only on these conditions is again a subcomplex.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


variable {J L : Type} {A : L → Set X}

/-- Every closed locus detected by the indicated tests. -/
structure CoordinateLocus (A : L → Set X) (B : Set (J → X)) : Prop where
  closed : IsClosed B
  tests : ∀ {x y : J → X}, (∀ i j, x i = x j ↔ y i = y j) →
    (∀ i l, x i ∈ A l ↔ y i ∈ A l) → x ∈ B → y ∈ B

namespace Prism

variable [LinearOrder ι]
    {T : Triangulation X ι} {U : Triangulation (J → X) (J → ι)}
    (h : Fits (ι := fun _ : J => ι) (X := fun _ => X) (fun _ => T) U)

include h in
theorem Fits.diagonal {x : J → X} {s : Finset (J → ι)}
    (hx : Carried (U.homeomorph x).val s) (i j : J) :
    x i = x j ↔ ∀ v ∈ s, v i = v j := by
  obtain ⟨hc,he⟩ := h x s hx
  have e : x i = x j ↔ (T.homeomorph (x i)).val = (T.homeomorph (x j)).val :=
    ⟨fun e => congrArg (fun z => (T.homeomorph z).val) e,fun e => T.homeomorph.injective (Subtype.ext e)⟩
  rw [e,he i,he j]
  exact equal_marginals_iff hc hx

include h in
theorem Fits.locus {B : Set (J → X)} (ha : ∀ l, OnFaces T (A l))
    (hb : CoordinateLocus A B) : OnFaces U B := by
  refine ⟨hb.closed,?_⟩
  intro x y hxy
  obtain ⟨s,hx,hy⟩ := hxy
  refine hb.tests (fun i j => (h.diagonal hx i j).trans (h.diagonal hy i j).symm) ?_
  intro i l
  have h' := h.projected_shared ⟨s,hx,hy⟩ i
  exact ⟨(ha l).shared h',(ha l).shared h'.symm⟩

end Prism

theorem coordinate_triangulation (J : Type) [Finite J] [Nonempty J] [T2Space X]
    {T : Triangulation X ι} (ha : ∀ l, OnFaces T (A l)) :
    ∃ U : Triangulation (J → X) (J → ι), ∀ B, CoordinateLocus A B → OnFaces U B := by
  let := Fintype.ofFinite J
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨U,hu⟩ := Prism.triangulation (ι := fun _ : J => ι)
    (X := fun _ => X) (fun _ => T)
  exact ⟨U,fun _ hb => hu.locus ha hb⟩

theorem coordinate_family [Finite J] [Nonempty J] [T2Space X]
    {T : Triangulation X ι} (ha : ∀ l, OnFaces T (A l))
    {B : Set (J → X)} {m : ℕ} {Z : Fin m → Set (J → X)}
    (hb : CoordinateLocus A B) (hz : ∀ j, CoordinateLocus A (Z j)) (he : ∀ j, Z j ⊆ B) :
    ComplexGeometry.AnalyticGeometry.Triangulates B Z := by
  obtain ⟨U,hu⟩ := coordinate_triangulation J ha
  exact (hu B hb).triangulates (fun j => hu _ (hz j)) he

end ANNS.ChapterIII.Triangulations
