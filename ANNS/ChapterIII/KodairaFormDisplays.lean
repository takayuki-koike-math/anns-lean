module

public import ANNS.ChapterIII.RealPullMap
public import ANNS.ChapterIII.RealAnyOverlap
public import ANNS.ChapterIII.KodairaRoot

/-! # ANNS v1.2 pp.483–484. The same real two-form in two systems of bundle frames -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms

open ComplexTangent Atlas HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Plurisubharmonic Plurisubharmonic.Strict
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    (K L : HolBundle.Object A 1) {x : X} {m n : ℕ}


/-- The base map is the identity. Only the indexing displays change. -/
def reframe (v : K.data.RealForms ⊤ 2) : L.data.RealForms ⊤ 2 :=
  K.data.pullReal (X:=TopCat.of X) (Y:=TopCat.of X) L.data (F:=𝟙 (TopCat.of X))
    (Atlas.identity A) ⊤ 2 v

variable {K L}

/-- Keep a's base coordinate and b's bundle frame. -/
def aligned (a : L.data.Display) (b : K.data.Display) : K.data.Display :=
  K.data.display a.chart a.admitted b.frame

theorem aligned_mem (a : L.data.Display) (b : K.data.Display) (ha : x ∈ a.base)
    (hb : x ∈ b.base) : x ∈ (aligned a b).base := ⟨a.source ha,b.valid hb⟩

theorem reframe_at (v : K.data.RealForms ⊤ 2) (a : L.data.Display) (b : K.data.Display)
    (ha : x ∈ a.base) (hb : x ∈ b.base) :
    realAt (reframe K L v) a x = realAt v (aligned a b) x := by
  let F := 𝟙 (TopCat.of X)
  have hc : F x ∈ (aligned a b).base := aligned_mem a b ha hb
  have he := K.data.pullReal_at (X:=TopCat.of X) (Y:=TopCat.of X) L.data (F:=F)
    (Atlas.identity A) v a (aligned a b) ha hc trivial
  refine he.trans ?_
  change Bidegree.back (Jacobian.hol (a.coords a) (a.e x)) (realAt v (aligned a b) x) = _
  rw [a.coords_self ha,back_one]

/-- Pulling along a given map and changing the indexing frame commute. -/
theorem reframe_pull {Y : Type} [TopologicalSpace Y] {B : Atlas Y}
    (N : HolBundle.Object B 1) {F : TopCat.of X ⟶ TopCat.of Y} (hf : A.Regular B F)
    (v : N.data.RealForms ⊤ 2) :
    reframe K L (N.data.pullReal (X:=TopCat.of Y) (Y:=TopCat.of X) K.data (F:=F) hf ⊤ 2 v) =
      N.data.pullReal (X:=TopCat.of Y) (Y:=TopCat.of X) L.data (F:=F) hf ⊤ 2 v := by
  apply real_ext
  intro a y ha _
  obtain ⟨b,hb⟩ := K.data.displays_cover y
  obtain ⟨c,hc⟩ := N.data.displays_cover (F y)
  refine (reframe_at (K:=K) (L:=L) _ a b ha hb).trans ?_
  have h₁ := N.data.pullReal_at (X:=TopCat.of Y) (Y:=TopCat.of X) K.data (F:=F)
    hf v (aligned a b) c (aligned_mem a b ha hb) hc trivial
  have h₂ := N.data.pullReal_at (X:=TopCat.of Y) (Y:=TopCat.of X) L.data (F:=F)
    hf v a c ha hc trivial
  exact h₁.trans h₂.symm

end ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms
