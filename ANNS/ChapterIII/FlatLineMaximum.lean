module

public import ANNS.ChapterIII.FlatLineCoordinates

/-! # ANNS III.2.197. The global logarithmic norm, and propagation of a zero on a compact space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology
open Descent Descent.Frame Potentials Plurisubharmonic Plurisubharmonic.Space Plurisubharmonic.Poles
variable {X : LocRingSpC} {U V W : Opens X.space} {M : Modules.Mod X.space.toRingedSpace}
variable (b : Framing M)

def weight (s : H0 M) (p : X.space) : WithBot ℝ :=
  potential (fun _ : Unit => atPoint b s p)

theorem vanishes (s : H0 M) (p : X.space) :
    weight b s p = ⊥ ↔ atPoint b s p = 0 := by
  unfold weight
  rw [pole]
  exact ⟨fun h => h (),fun h _ => h⟩

theorem psh (h : IsComplexSpace X) (d : Unitary b) (s : H0 M) :
    PshOn (base h) (weight b s) univ := by
  intro p _
  obtain ⟨i,hi⟩ := covers b p
  let f : X.space → ℂ := ReducedFunctions.eval (R:=X) (localValue b s i)
  have hf (y : b.family i) : X.value y (localValue b s i) = f y.val := by
    obtain ⟨y,hy⟩ := y
    simp only [f,ReducedFunctions.eval,dite_eq_left hy]
  obtain ⟨a,S,g,ho,hx,hg,he⟩ := log_sections_on h (fun _ : Unit => localValue b s i)
    (v:=fun _ => f) (fun _ y => hf y) p hi
  refine ⟨a,S,g,ho,hx,hg,?_⟩
  filter_upwards [(b.family i).isOpen.mem_nhds hi,he] with y hy ey
  refine Eq.trans ?_ ey
  have e := (atPoint_norm b d s i ⟨y,hy⟩).trans (congrArg norm (hf ⟨y,hy⟩))
  change ‖atPoint b s y‖ = ‖f y‖ at e
  simp only [weight,potential,sumSq,e]

theorem propagate [CompactSpace X.space] [ConnectedSpace X.space]
    (h : IsComplexSpace X) (d : Unitary b) (s : H0 M) {p : X.space}
    (hp : atPoint b s p = 0) : ∀ y, atPoint b s y = 0 := by
  obtain ⟨c,hc⟩ := lemma_2_91 (psh b h d s)
  intro y
  exact (vanishes b s y).mp (((hc y).trans (hc p).symm).trans ((vanishes b s p).mpr hp))

theorem ext_zero (h : IsComplexSpace X) (r : Reduced X) (d : Unitary b) (s : H0 M)
    (hs : ∀ y, atPoint b s y = 0) : s = 0 := by
  apply sec_ext b.total
  intro i
  have he : localValue b s i = 0 := by
    apply ReducedFunctions.ext h r
    intro y
    rw [map_zero,← norm_eq_zero,← atPoint_norm b d,hs,norm_zero]
  let l : (⊤ : Opens X.space) ⊓ b.family i ≤ b.family i := inf_le_right
  have e := (restrict_local b s i l).symm
  rw [he,map_zero] at e
  rw [show resM (M:=M) (inf_le_left : ⊤ ⊓ b.family i ≤ ⊤) 0 = 0 from map_zero _]
  exact (vec_val (b.frame i) l (resM le_top s)).symm.trans (by rw [e,map_zero])

theorem no_zeros [CompactSpace X.space] [ConnectedSpace X.space]
    (h : IsComplexSpace X) (r : Reduced X) (d : Unitary b)
    {s : H0 M} (hs : s ≠ 0) (i : b.I) (p : b.family i) :
    X.value p (localValue b s i) ≠ 0 := by
  intro e
  apply hs
  apply ext_zero b h r d
  apply propagate b h d s (p:=p.val)
  rw [← norm_eq_zero,atPoint_norm b d s i p,e,norm_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine



