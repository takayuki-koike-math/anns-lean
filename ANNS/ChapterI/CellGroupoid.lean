module

public import ANNS.ChapterI.CellPi
public import Mathlib.Analysis.Convex.Contractible

/-! # Recover a representation from weights on the fundamental groupoid
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    {U V : Set X} {w v : (I → X) → G} {p : I → X} {a b c : I}

variable {o x y z : X}

open Path.Homotopic.Quotient

/-- Close up a path using an arbitrary choice of paths from the base point. -/
def based (s : ∀ x,Path o x) (p : Path x y) : Pi1 X o :=
  loopClass (((s x).trans p).trans (s y).symm)

theorem based_mul (s : ∀ x,Path o x) (p : Path x y) (q : Path y z) :
    based s p * based s q = based s (p.trans q) := by
  apply MulOpposite.unop_injective
  apply CategoryTheory.End.ext
  change (mk (((s x).trans p).trans (s y).symm)).trans
    (mk (((s y).trans q).trans (s z).symm)) =
    mk (((s x).trans (p.trans q)).trans (s z).symm)
  simp only [mk_trans,mk_symm,trans_assoc]
  rw [← trans_assoc (symm (mk (s y))) (mk (s y)),symm_trans,refl_trans]

def readPath (s : ∀ x,Path o x) (φ : Pi1 X o →* G) (p : I → X) : G :=
  if hp : Continuous p then φ (based s (⟨⟨p,hp⟩,rfl,rfl⟩ : Path (p 0) (p 1))) else 1

theorem readPath_path (s : ∀ x,Path o x) (φ : Pi1 X o →* G) (p : Path x y) :
    readPath s φ p = φ (based s p) := by
  rcases p with ⟨p,rfl,rfl⟩
  unfold readPath
  split
  · rfl
  · exact False.elim (by apply ‹¬ Continuous _›; exact p.continuous)

theorem readPath_loop (s : ∀ x,Path o x) (h : s o = Path.refl o)
    (φ : Pi1 X o →* G) (p : Path o o) : readPath s φ p = φ (loopClass p) := by
  rw [readPath_path]
  apply congrArg φ
  apply MulOpposite.unop_injective
  apply CategoryTheory.End.ext
  change mk (((s o).trans p).trans (s o).symm) = mk p
  rw [h]
  simp

theorem square_paths (F : I × I → X) (hF : Continuous F) :
    ∃ (p : Path (F (0,0)) (F (1,0))) (q : Path (F (1,0)) (F (1,1)))
      (r : Path (F (0,0)) (F (0,1))) (s : Path (F (0,1)) (F (1,1))),
      (∀ t,p t = F (t,0)) ∧ (∀ t,q t = F (1,t)) ∧
      (∀ t,r t = F (0,t)) ∧ (∀ t,s t = F (t,1)) ∧
      (p.trans q).Homotopic (r.trans s) := by
  let p : Path ((0,0) : I × I) (1,0) := ⟨⟨fun t ↦ (t,0),by fun_prop⟩,rfl,rfl⟩
  let q : Path ((1,0) : I × I) (1,1) := ⟨⟨fun t ↦ (1,t),by fun_prop⟩,rfl,rfl⟩
  let r : Path ((0,0) : I × I) (0,1) := ⟨⟨fun t ↦ (0,t),by fun_prop⟩,rfl,rfl⟩
  let s : Path ((0,1) : I × I) (1,1) := ⟨⟨fun t ↦ (t,1),by fun_prop⟩,rfl,rfl⟩
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,zero_mem⟩
  have e := (SimplyConnectedSpace.paths_homotopic (p.trans q) (r.trans s)).map ⟨F,hF⟩
  simp only [Path.map_trans] at e
  exact ⟨p.map hF,q.map hF,r.map hF,s.map hF,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl,e⟩

theorem flat_readPath (s : ∀ x,Path o x) (φ : Pi1 X o →* G) : FlatOn univ (readPath s φ) := by
  constructor
  · intro x _
    change readPath s φ (Path.refl x) = 1
    rw [readPath_path]
    suffices based s (Path.refl x) = 1 by rw [this,map_one]
    apply MulOpposite.unop_injective
    apply CategoryTheory.End.ext
    change mk (((s x).trans (Path.refl x)).trans (s x).symm) = refl o
    simp
  · intro F hF _
    obtain ⟨a,b,c,d,ha,hb,hc,hd,h⟩ := square_paths F hF
    rw [← funext ha,← funext hb,← funext hc,← funext hd,readPath_path,readPath_path,
      readPath_path,readPath_path,← map_mul,← map_mul,based_mul,based_mul]
    apply congrArg φ
    apply MulOpposite.unop_injective
    apply CategoryTheory.End.ext
    change mk (((s _).trans (a.trans b)).trans (s _).symm) =
      mk (((s _).trans (c.trans d)).trans (s _).symm)
    simp only [mk_trans (s _),mk_trans ((s _).trans _),Path.Homotopic.Quotient.eq.mpr h]

theorem paths_from [PathConnectedSpace X] (o : X) :
    ∃ s : ∀ x,Path o x,s o = Path.refl o := by
  refine ⟨fun x ↦ if h : o=x then (Path.refl o).cast rfl h.symm else
    PathConnectedSpace.somePath o x,by simp⟩

end ANNS.AlgebraicTopology.Cell
