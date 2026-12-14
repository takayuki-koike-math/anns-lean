module

public import ANNS.ChapterI.CarlemanForms

/-! # Continuity on the product of a coordinate neighborhood and the sphere
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Carleman
open Metric

variable {n : ℕ} {a : Mat n} {u v φ : Scalar n} {Y Z : Vec n} {x : X n}

theorem continuous_size : Continuous (size (n := n)) :=
  continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2

theorem continuous_act (ha : Regular a) (i : Fin n) :
    Continuous (fun t : X n × X n ↦ act a t.1 t.2 i) :=
  continuous_finsetSum _ fun j _ ↦ ((ha.1 i j).continuous.comp continuous_fst).mul
    ((continuous_apply j).comp continuous_snd)

theorem continuous_q (ha : Regular a) :
    Continuous (fun t : X n × X n ↦ q a t.1 t.2) :=
  continuous_finsetSum _ fun i _ ↦ (continuous_act ha i).mul ((continuous_apply i).comp continuous_snd)

theorem continuous_gradForm (ha : Regular a) (hY : Smooth Y) (H : ℝ) :
    Continuous (fun t : X n × X n ↦ gradForm a Y H t.1 t.2) := by
  refine (Continuous.sub (continuous_const.mul ?_) ?_).add
    ((continuous_const.sub ((div_smooth hY).continuous.comp continuous_fst)).mul (continuous_q ha))
  · exact continuous_finsetSum _ fun i _ ↦ (continuous_act ha i).mul
      (continuous_finsetSum _ fun j _ ↦ ((d_smooth i (hY j)).continuous.comp continuous_fst).mul
        ((continuous_apply j).comp continuous_snd))
  · exact continuous_finsetSum _ fun i _ ↦ ((hY i).continuous.comp continuous_fst).mul
      (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦
        (((d_smooth i (ha.1 j k)).continuous.comp continuous_fst).mul
          ((continuous_apply k).comp continuous_snd)).mul ((continuous_apply j).comp continuous_snd))

theorem continuous_mass (ha : Regular a) (hp : ContDiff ℝ ∞ φ) (H : ℝ) :
    Continuous (mass (flux a φ) (energy a φ) H) := by
  have h := flux_smooth ha hp
  have he : ContDiff ℝ ∞ (energy a φ) := along_smooth h hp
  exact (along_smooth h he).continuous.add (((div_smooth h).continuous.sub continuous_const).mul he.continuous)

end ANNS.Carleman
