# Finite Ueda type and the growth threshold

[ANNS V.4.6](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=746) · [Koike–Takakura, Theorem 1.3 (2)](https://arxiv.org/abs/2612.26812) · [日本語](README.ja.md)

[FiniteGrowthExample.lean](FiniteGrowthExample.lean) uses the public supplement to express the infimum in Theorem 1.3 (2) in terms of `ANNS.ChapterIV.SmoothCurve.FiniteType Y m`. Run it in the supplement’s manifold workspace. Its only direct import is `Bridges.FiniteGrowth`.

Let $Y$ be the smooth, compact, connected support of a reduced effective divisor $D$ on a connected complex surface. Assume that $Y$ has a Kähler neighborhood and unitary flat normal frames. The Lean statement also specifies a Hausdorff, second-countable ambient space. Finite type $m$ means that $m>0$ and a defining system exists at order $m$ but none exists at order $m+1$.

Choose any smooth Hermitian metric on $[D]$ and let $r$ be the norm of its canonical section. An [exponent $\beta>0$ is admissible](https://github.com/takayuki-koike-math/divisor-neighborhoods/blob/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a/Bridges/GrowthV7.lean#L113-L125) if some punctured neighborhood of $Y$ carries a smooth strictly plurisubharmonic function $\Phi$ with $\Phi\to+\infty$ and $\Phi=O(r^{-\beta})$ as one approaches $Y$. The example gives $m$ as the infimum of these exponents. It makes no assertion about attainment.

## How V.4.6 enters the supplement

- [Part (i)](https://github.com/takayuki-koike-math/divisor-neighborhoods/blob/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a/Bridges/FiniteUpper.lean#L79-L102) gives a potential at each exponent above $m$.
- For $0<\beta<m$, choose $\beta<b<m$. The bound at $\beta$ implies $\Phi=o(r^{-b})$. [Part (ii)](https://github.com/takayuki-koike-math/divisor-neighborhoods/blob/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a/Bridges/FiniteLower.lean#L57-L93) then forces constancy on a smaller punctured neighborhood, contradicting divergence.
- The supplement [compares the order conventions](https://github.com/takayuki-koike-math/divisor-neighborhoods/blob/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a/Bridges/FiniteGrowth.lean#L63-L82) and [proves the infimum formula from normal frames](https://github.com/takayuki-koike-math/divisor-neighborhoods/blob/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a/Bridges/FiniteGrowth.lean#L139-L155). The example combines those results at a finite order.

## Reproduce the check

Use Linux or WSL, Git, Elan and Python 3.10 or later. Run the following from this folder with a local ANNS v0.89.0 source tree. Change the first line to its absolute path. The [supplement](https://github.com/takayuki-koike-math/divisor-neighborhoods/tree/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a) pins Lean `v4.37.0-rc1` and mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

[The dependency snapshot](sources-current.json) records the 7,928 ANNS modules selected by the supplement’s [preparation script](https://github.com/takayuki-koike-math/divisor-neighborhoods/blob/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a/Bridges/prepare.py) for all its manifold proofs. The original snapshot differs in two groups, `ANNS.ChapterIII` and `ANNSUeda`. The commands replace the snapshot only in a new temporary clone, keeping the script and all Lean sources unchanged. The script checks the source hashes before creating the build directory.

```sh
anns=/absolute/path/to/anns-lean
set -eu
example=$PWD
work=$(mktemp -d)
git clone https://github.com/takayuki-koike-math/divisor-neighborhoods.git "$work/paper"
git -C "$work/paper" checkout --detach a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a
cp "$example/sources-current.json" "$work/paper/Bridges/sources.json"
python3 "$work/paper/Bridges/prepare.py" --anns "$anns" --dest "$work/build"
cd "$work/build"
lake exe cache get
lake build Bridges.FiniteGrowth
lake env lean -DwarningAsError=true "$example/FiniteGrowthExample.lean"
```

The axiom report for `DivisorNeighborhoods.VersionSeven.Examples.finiteGrowthThreshold` lists `propext`, `Classical.choice` and `Quot.sound`.
