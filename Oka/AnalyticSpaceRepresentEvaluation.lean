module

public import Oka.AnalyticSpaceRepresentValues

/-! The common residue is continuous and gives compatible chart evaluations. The germ sheaf and the global scalars therefore admit an analytic atlas. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace Problem.Cover
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {F : Problem Y}
variable (c : Cover F) {P Q : Opens (Points F)} {i j : Y}

theorem ev_view (x : (c.chart i).area P) (p : P) (e : (c.chart i).base x.val = p.val)
    (s : Coeff (sheaf c) P) :
    (c.chart i).source.A.ev x ((c.chart i).source.T.map _ (view c i P s)) =
      residue c p s :=
  (eval_germ (c.chart i).source.T x.property _).symm.trans (residue_view c x p e s)

theorem continuous (s : Coeff (sheaf c) P) : Continuous (fun p : P => residue c p s) := by
  apply continuous_def.mpr
  intro U h
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  let i := projection p.val
  let C := c.chart i
  let v := C.source.T.map _ (view c i P s)
  let A := (fun x : C.area P => C.source.A.ev x v) ⁻¹' U
  have d : IsOpen (C.base '' (Subtype.val '' A)) :=
    C.open_map _ ((C.area P).isOpen.isOpenMap_subtypeVal _ (h.preimage (C.source.A.cont v)))
  refine ⟨_,?_,d.preimage (continuous_subtypeVal (p := fun t => t ∈ P)),?_⟩
  · rintro q ⟨y,⟨x,u,rfl⟩,e⟩
    change residue c q s ∈ U
    exact (ev_view c x q e s) ▸ (show C.source.A.ev x v ∈ U from u)
  obtain ⟨x,e⟩ := representative c p
  exact ⟨x.val,⟨x,show C.source.A.ev x v ∈ U from (ev_view c x p e s).symm ▸ hp,rfl⟩,e⟩

def evaluated : Evaluated (sheaf c) where
  ev := residue c
  res := residue_res c
  continuous := continuous c

theorem compatible (i : Y) :
    Evaluated.Compatible (c.chart i).source.T (evaluated c) (arrow c i) where
  toOpenChart := openChart c i
  values _ s x := ev_view c x _ rfl s

def constant (z : ℂ) : Pieces c (⊤ : Opens (Points F)) :=
  fun i => (c.chart i).source.scalars z

theorem constant_match (z : ℂ) : Match (constant c z) := by
  intro i j T f g _ t _ _
  exact (f.scalar t z).trans (g.scalar t z).symm

def constants (z : ℂ) : Coeff (sheaf c) ⊤ :=
  assemble (constant_match c z)

theorem view_const (i : Y) (z : ℂ) :
    view c i ⊤ (constants c z) = (c.chart i).source.scalars z :=
  assemble_view (constant_match c z) i

def scalars : ℂ →+* Coeff (sheaf c) ⊤ where
  toFun := constants c
  map_zero' := ext_views fun i => (view_const c i _).trans ((map_zero _).trans (map_zero _).symm)
  map_one' := ext_views fun i => (view_const c i _).trans ((map_one _).trans (map_one _).symm)
  map_add' z w := by
    apply ext_views
    intro i
    rw [view_const,map_add,map_add,view_const,view_const]
  map_mul' z w := by
    apply ext_views
    intro i
    rw [view_const,map_mul,map_mul,view_const,view_const]

theorem covered : Evaluated.Covered (evaluated c) (scalars c) :=
  fun p => ⟨_,_,arrow c (projection p),compatible c _,view_const c _,c.at_point p⟩
end Problem.Cover
end Oka.Grauert.AnalyticSpace
