module

public import ANNS.ChapterIII.PoincareDeck
public import ANNS.ChapterIII.PullbackChart

/-! # ANNS v1.2 p.516. Admissible coordinates given by arbitrary sheets of a disk cover -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.PoincareDescent

open ANNS.ChapterIII.Uniformization (unit inside center flip flip_zero flip_self flip_flip
  flip_mem flip_analytic denominator)

open ComplexTangent Atlas Tangent FubiniStudy
open Hypersurface (plane)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}
    {p : Y → X} (hp : IsCoveringMap p)
    (u : (Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas)


def sheet (y : Y) : OpenPartialHomeomorph X disk :=
  (hp.isLocalHomeomorph.localInverseAt y).trans u.toHomeomorph.toOpenPartialHomeomorph

theorem sheet_mem (y : Y) : p y ∈ (sheet hp u y).source :=
  ⟨hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source,mem_univ _⟩

theorem sheet_inverse (y : Y) : ⇑(sheet hp u y).symm = projection hp u := by
  funext z
  exact congrFun (hp.isLocalHomeomorph.localInverseAt_symm y) (u.e.symm z)

theorem sheet_hol (y : Y) {x : X} (hx : x ∈ (sheet hp u y).source) :
    A.RegularAt diskAtlas (sheet hp u y) x :=
  (u.hol _).comp (Lift.inverse A hp.isLocalHomeomorph y hx.1)

theorem sheet_proj (y : Y) {x : X} (hx : x ∈ (sheet hp u y).source) :
    projection hp u (sheet hp u y x) = x := by
  rw [← sheet_inverse hp u y]
  exact (sheet hp u y).left_inv hx

def liftChart (y : Y) : OpenPartialHomeomorph X (H 1) := (sheet hp u y).trans diskChart

theorem lift_mem (y : Y) : p y ∈ (liftChart hp u y).source :=
  ⟨sheet_mem hp u y,disk_source _⟩

theorem lift_admitted (y : Y) : A.Admits ⟨1,liftChart hp u y⟩ := by
  refine pull_chart (sheet hp u y) (fun _ hx ↦ sheet_hol hp u y hx) ?_
    (show diskAtlas.Admits ⟨1,diskChart⟩ from diskAtlas.admits_chart origin)
  intro z _
  rw [sheet_inverse]
  exact ((Lift.projection A hp.isLocalHomeomorph).comp u.inv) z

theorem lift_inside (y : Y) {z : H 1} (hz : z ∈ (liftChart hp u y).target) :
    ‖z 0‖ < 1 := (disk_target z).mp hz.1

variable [ConnectedSpace X]

include u in
theorem hits (x : X) : ∃ y, p y = x := by
  let _ := A.locally_path_connected
  let _ : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨y,hy⟩ := hp.comp_subtypeVal_pathComponent_surjective (u.e.symm origin) x
  exact ⟨y,hy⟩

/-- Choose one sheet over each point. The metric comparison will be proved
for *any* two sheets before making use of this choice. -/
def index (x : X) : Y := (hits hp u x).choose

theorem index_spec (x : X) : p (index hp u x) = x := (hits hp u x).choose_spec

def atlas : Atlas X where
  chart i := ⟨1,liftChart hp u (index hp u i)⟩
  mem i := by
    have h := lift_mem hp u (index hp u i)
    rw [index_spec hp u i] at h
    exact h
  transition i j _ hi hj := (lift_admitted hp u _).transition (lift_admitted hp u _) hi hj

theorem pure : (atlas hp u).Pure 1 := fun _ ↦ rfl

theorem equivalent : A.Equivalent (atlas hp u) := by
  have h (x : X) : A.Admits ((atlas hp u).chart x) := lift_admitted hp u _
  exact ⟨fun x ↦ (h x x ((atlas hp u).mem x)).1,fun x ↦ (h x x ((atlas hp u).mem x)).2⟩

def toDiskCharts : A.Biholo (atlas hp u) :=
  ⟨Equiv.refl X,(equivalent hp u).1,(equivalent hp u).2⟩

end ANNS.ChapterIII.ComplexGeometry.PoincareDescent
