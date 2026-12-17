module

public import ANNS.ChapterIII.UnderlyingSmooth
public import ANNS.ChapterIII.MetricInvariants

/-! # ANNS III.2. Differential cocycle and passage to the distinguished point frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

namespace Pure

variable (h : A.Pure n) (k : B.Pure m)

open OneOne Jacobian NormalCoordinates
open scoped Matrix ComplexOrder

variable {e d c : OpenPartialHomeomorph X (H n)} {z : H n}

abbrev between (e d : OpenPartialHomeomorph X (H n)) := e.symm.trans d

theorem at_point (he : x ∈ e.source) (hd : x ∈ d.source) :
    e x ∈ (between e d).source :=
  ⟨e.map_source he,by change e.symm (e x) ∈ d.source; rwa [e.left_inv he]⟩

theorem trans_at (he : x ∈ e.source) (d : OpenPartialHomeomorph X (H n)) :
    between e d (e x) = d x := congrArg d (e.left_inv he)

theorem hol_self (hz : z ∈ e.target) : hol (between e e) z = 1 := by
  have ht : (between e e : H n → H n) =ᶠ[𝓝 z] id :=
    (e.open_target.eventually_mem hz).mono fun _ hy ↦ e.right_inv hy
  rw [hol,ht.fderiv_eq,← hol_id z]
  rfl

theorem cocycle (he : A.Admits ⟨n,e⟩) (hd : A.Admits ⟨n,d⟩) (hc : A.Admits ⟨n,c⟩)
    (hz : z ∈ (between e d).source) (hz' : e.symm z ∈ c.source) :
    hol (between d c) (between e d z) * hol (between e d) z = hol (between e c) z := by
  have h1 := ((transition he hd).forward _ hz).differentiableAt
  have h2 := ((transition hd hc).forward (between e d z) (at_point hz.2 hz')).differentiableAt
  have h3 : between d c ∘ between e d =ᶠ[𝓝 z] between e c :=
    ((between e d).open_source.eventually_mem hz).mono fun _ hy ↦ trans_at hy.2 _
  rw [← hol_comp h2 h1,hol,h3.fderiv_eq]
  rfl

def toPoint (h : A.Pure n) (e : OpenPartialHomeomorph X (H n)) (z : H n) : Mat n :=
  hol (between e (h.coord (e.symm z))) z

theorem toPoint_self (x : X) : h.toPoint (h.coord x) (h.coord x x) = 1 := by
  rw [toPoint,(h.coord x).left_inv (h.mem _)]
  exact hol_self ((h.coord x).map_source (h.mem _))

theorem toPoint_ne (he : A.Admits ⟨n,e⟩) (hz : z ∈ e.target) : (h.toPoint e z).det ≠ 0 :=
  (transition he (h.admitted _)).det_ne (a := z) ⟨hz,h.mem _⟩

theorem toPoint_change (he : A.Admits ⟨n,e⟩) (hd : A.Admits ⟨n,d⟩)
    (hz : z ∈ (between e d).source) :
    h.toPoint d (between e d z) * hol (between e d) z = h.toPoint e z := by
  have ht : d.symm (between e d z) = e.symm z := d.left_inv hz.2
  rw [toPoint,ht,toPoint]
  exact cocycle he hd (h.admitted _) hz (h.mem _)

end Pure

end Atlas

end ANNS.ChapterIII.ComplexGeometry
