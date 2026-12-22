# III.2.94–95　閉多重極集合の除去

ANNS v1.2 pp.452–453。入口は `import ANNS.ChapterIII.PluripolarRemoval`。
[最小例](../Examples/PluripolarRemoval.lean) と [依存検査](../Verification/PluripolarRemovalAudit.lean)。

## 多様体上の主張

`ComplexGeometry.Atlas.lemma_2_94` は補集合からの近傍フィルター `𝓝[Eᶜ] x` で取った limsup、補集合での一致と全域での一意性を同時に返す。
`Pluripolar.removable_iff` と `Pluripolar.removable_pluriharmonic_iff` はそれぞれ局所上界、ノルムの局所上界が必要十分であることを示す。
`Pluripolar.continuous_psh` と `Pluripolar.continuous_pluriharmonic` では元の関数が全域で連続と仮定する。

1. `Removal.barrier_window` で連結近傍と非正の定義関数 φ を選ぶ。近傍を縮めても有限値点が残るのは III.2.83 による。
2. `Removal.family_psh` で補集合上の u に εφ を足し、集合上では −∞ とする。上半連続性には u の局所上界を使う。−∞ の点の平均不等式は下から接する定数 −∞ で十分。
3. `Removal.envelope_off` はすべての実数 ε > 0 に対して III.2.86 を適用し、φ の有限値点で極限を取る。III.2.82 の一意性が補集合全体での一致を与える。
4. `Removal.envelope_eq` では上半連続正則化の最小性を双方向に使い、局所包絡が補集合からの limsup に一致することを示す。これで局所的な選択によらず貼り合う。
5. `lemma_2_94_pluriharmonic` では実部と虚部のそれぞれについて両符号の延長の和が恒等的に 0 であると示し、III.2.84 を適用する。
   `remark_2_95` は開分離から作った局所定数関数を延長する。補集合の稠密性により延長の値も 0 または 1 しか取れない。

## 交点の反例

`ComplexGeometry.AnalyticGeometry.Potentials.Crossing.counterexample_2_94` は III.2.31(iii) の被約複素空間 xy = 0 を用いる。
`log_formula` と `only_pole` は log(|x|² + |y|²) の −∞ 集合が原点だけであることを示す。
片方の軸で 0、他方で 1 の関数は原点以外で局所定数であり、有界かつ多重劣調和である。
`no_germ` は局所延長すら否定する。III.2.39 の二つの枝の芽の非包含性から任意の近傍に両方の値が現れる。
上半連続性が原点の値を 1 以上にするので原点は局所最大点となり、III.2.90 と矛盾する。
