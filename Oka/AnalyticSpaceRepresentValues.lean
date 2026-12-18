module

public import Oka.AnalyticSpaceRepresentExtension
public import Oka.EvaluatedSpace

/-! Chart evaluations agree at every point and give well-defined complex-valued residues on the glued sheaf. -/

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

theorem openChart (i : Y) : Ringed.OpenChart (arrow c i) where
  embedding := (c.chart i).embedding
  sections _ h := view_bijective (c := c) (i := i)
    (by intro p u; obtain ⟨x,rfl⟩ := h u; exact (c.chart i).mem x)

def residueAt (i : Y) (x : (c.chart i).area P) : Coeff (sheaf c) P →+* ℂ :=
  ((c.chart i).source.residue x.val).comp (atChart c i x)

theorem residue_eq (x : (c.chart i).area P) (y : (c.chart j).area P)
    (h : (c.chart i).base x.val = (c.chart j).base y.val) (s : Coeff (sheaf c) P) :
    residueAt c i x s = residueAt c j y s := by
  let f := pointIn (X := (c.chart i).source) x.val
  let g := pointIn (X := (c.chart j).source) y.val
  have k : Related f g := ⟨h⟩
  have a : Regular (show sections c P from s).val := (show sections c P from s).property
  have d := a.2 i j f g k star x.property y.property
  exact (f.residue star _).symm.trans
    ((congrArg (pt.residue star) d).trans (g.residue star _))

theorem representative (p : P) :
    ∃ x : (c.chart (projection p.val)).area P, (c.chart (projection p.val)).base x.val = p.val := by
  obtain ⟨y,h⟩ := c.at_point p.val
  exact ⟨⟨y,show (c.chart (projection p.val)).base y ∈ P from h.symm ▸ p.property⟩,h⟩

def residue (p : P) : Coeff (sheaf c) P →+* ℂ :=
  residueAt c (projection p.val) (representative c p).choose

theorem residue_view (x : (c.chart i).area P) (p : P) (e : (c.chart i).base x.val = p.val)
    (s : Coeff (sheaf c) P) :
    (c.chart i).source.residue x.val (germ (c.chart i).source.R x.property (view c i P s)) =
      residue c p s := by
  rw [view_germ]
  exact residue_eq c x _ (e.trans (representative c p).choose_spec.symm) s

theorem residue_res (l : Q ≤ P) (p : Q) (s : Coeff (sheaf c) P) :
    residue c p (ρ (sheaf c) l s) = residue c (⟨p.val,l p.property⟩ : P) s := by
  let x := (representative c p).choose
  let y : (c.chart (projection p.val)).area P := ⟨x.val,l x.property⟩
  exact residue_eq c y _ ((representative c p).choose_spec.trans
    (representative c (⟨p.val,l p.property⟩ : P)).choose_spec.symm) s
end Problem.Cover
end Oka.Grauert.AnalyticSpace
