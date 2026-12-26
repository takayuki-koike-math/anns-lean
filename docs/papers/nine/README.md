# Nine successive blow-ups along a smooth plane cubic

[日本語](README.ja.md) · [ANNS v1.2, V §6.3, p. 752](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=770) · [Chen–Filip–Sun–Tosatti–Zhang, Corollary 1.2](https://arxiv.org/pdf/2609.26716v1#page=2)

[**`ANNSExamples.Nine.nine_point_semipositive`**](NinePoint.lean#L273-L280) gives a smooth Hermitian metric on the anticanonical line bundle. Its curvature is semipositive everywhere and zero on a neighborhood of the final strict transform.

The inputs are a nonzero homogeneous cubic `f`, smoothness `f.Simple` (a nonzero differential at every zero in each standard affine chart), and [`Along f A Z 9`](NinePoint.lean#L45-L50). Starting in the projective plane, each step takes any point on the current curve and any ANNS blow-up chart centered there. The curve at the next step is the [closure of the preimage away from the center](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/DPStrictClosure.lean#L27-L28). Infinitely near centers are allowed. [`exists_along`](NinePoint.lean#L253-L269) shows that sequences of any length exist.

## Derivation

This example derives the statement quoted in the notes using the [Koike–Takakura paper](https://arxiv.org/abs/2612.34962) and its [Lean supplement](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/tree/385ebde59ad3ff9e07451fd3d161b7154105a7a5). It covers the smooth cubic case in the ANNS point blow-up model. The five authors' proof and their general classification are outside its scope.

1. [The initial curve](NinePoint.lean#L121-L162) is an anticanonical divisor of genus one. Its divisor bundle has degree nine on the curve.
2. [Each step](NinePoint.lean#L73-L104) uses [`KT3.CI.DP.Realizes.first`](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/DPRealizedCut.lean#L46-L66) and [`KT3.CI.DP.Blow.anticanonical`](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/DPCanonicalFano.lean#L37-L41). Restriction subtracts one point. [Kählerness](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/DPKahler.lean#L88-L95) and the [descent of holomorphic one-forms](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/DPDescent.lean#L67) preserve the vanishing of $H^1(X,\mathcal O_X)$. Consequently the [comparison](NinePoint.lean#L166-L176) required by the supplement is the unique linear isomorphism between two zero spaces.
3. After nine steps the degree is zero. [`KT3.CI.DP.Flag.metric_of_flag`](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/DPApplication.lean#L49-L74) applies to the strict transform inside the final surface. It handles both torsion and non-torsion restrictions. No ampleness on the eighth surface is needed. The [del Pezzo specialization](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/Corollary13Curve.lean#L43-L56) would require that extra condition.

## Checking the example

This file runs outside the ANNS library. Use a fresh Linux or WSL checkout of the supplement, with its [pinned dependencies](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lake-manifest.json), Git, Python 3.10 or later, and Elan. From the directory containing `NinePoint.lean`, run

```sh
# Run from the directory containing NinePoint.lean.
example="$PWD/NinePoint.lean"
git clone https://github.com/takayuki-koike-math/ueda-global-complete-intersections.git paper
cd paper
git checkout --detach 385ebde59ad3ff9e07451fd3d161b7154105a7a5
python3 verify.py --check
export LEAN_NUM_THREADS=4
lake exe cache get
lake build PaperImports @anns/+ANNS.ChapterIII.PlaneCurveAffine @anns/+ANNS.ChapterIII.FubiniStudyMetric
LEAN_NUM_THREADS=1 lake env python3 verify.py -j 2 --output .build/lean
lake env sh -c 'LEAN_PATH="$PWD/.build/lean:$LEAN_PATH" lean -DautoImplicit=false -DwarningAsError=true "$1"' sh "$example"
```

If the paper's `.build/lean` already exists from a successful verification of this commit, keep it and skip the `verify.py --output` step. The explicit ANNS module targets supply imports for the example beyond the supplement's `PaperImports`.

## Compatibility check

Lean `4.37.0-rc1` checked the example with warnings treated as errors. The seven axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. The kernel replayed all 59 declarations in the example. These checks passed both with the paper's pinned environment and with the ANNS and Oka build for the release containing this example.

We also checked the 1,099 modules of the supplement that the example imports directly or indirectly. With this release of ANNS, the Lean kernel replayed proof terms from 1,098 modules. We recompiled [`NormalJacobian`](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/NormalJacobian.lean) from the pinned public source.

To check the example with this release of ANNS, keep the same shell and the paper's compiled modules. Point `anns` at a separate checkout of this release where `lake build ANNS Oka` has succeeded. The paper's two auxiliary libraries retain their pinned versions.

```sh
# From the same shell, with ANNS and Oka already built in the other checkout.
anns=/absolute/path/to/anns-lean
lake env sh -c '
  aux="$PWD/.lake/packages/UedaTypeLinearization/LeanProjects"
  libs="$aux/UedaTypeLinearization/.lake/build/lib/lean:$aux/SiegelMajorant/.lake/build/lib/lean"
  export LEAN_PATH="$PWD/.build/lean:$libs:$1/.lake/build/lib/lean:$LEAN_PATH"
  lean -DautoImplicit=false -DwarningAsError=true "$2"
' sh "$anns" "$example"
```

This command checks the example against the selected imports. It skips the separate kernel replay of the supplement and leaves the paper's build and dependency manifest unchanged.
