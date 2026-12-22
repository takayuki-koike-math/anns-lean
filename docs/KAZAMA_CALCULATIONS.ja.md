# III.2.198–200　回転差分と二円環の複体

ANNS v1.2 pp.542–546。入口は `import ANNS.ChapterIII.KazamaCalculations`。
[利用例](../Examples/KazamaCalculations.lean) と [依存・公理の検査](../Verification/KazamaCalculationsAudit.lean)。
Oka 側の第50–56分冊を含む Kazama の計算を ANNS の索引に接続した。Laurent 展開には固定版 Oka の `Oka.LaurentNegative`、閉値域には第I章の結果を利用する。

## 証明の範囲

1. `ANNS.ChapterIII.Kazama` の `operator` は回転差分 b(uw) − b(w)。`Space` はコンパクト上一様収束の位相をもつ正則関数空間、`Coker` は商位相をもつ余核である。無理数 θ の回転に対し、式 (233) の指数下界 `Bound (phase θ)` があれば Laurent 定数項による位相線形同型 `quotient` が得られる。下界がなければ非 Hausdorff かつ無限次元となる。`finite_iff`、`hausdorff_iff`、`dichotomy` を参照。
2. `Kazama.Suspension` の `quotient_map` と `orbit_iff` は商写像・軌道同値、`restricted_manifold` と `restricted_pure` は純2次元の複素多様体構造を与える。`projection_holomorphic` は被覆上の正則性との同値。`intersection_eq` は二つの座標領域の重なりを明示する。
3. 二円環の複体の零次・一次を回転差分の核と余核に送る位相線形同型が `zeroIso` と `oneIso`。後者は重なりの二成分の平均の差で与える。`zero_natural` と `one_natural` は制限との可換性。ここに (233) は不要である。`one_dichotomy` は III.2.198 の二分法をこの一次商に移す。
4. `Limit hu false` は円板、`Limit hu true` は穴あき円板の半径を縮めた余核の帰納極限。(233) の下で `punctureIso` は中心を除く制限の線形同型、`iso_coefficient` と `iso_puncture` は双方の定数項の一致を与える。

## 構造層のコホモロジー

[III.2.198–200 の比較](KAZAMA_COMPARISON.ja.md) では二円環の複体から実際の構造層コホモロジーへの位相比較、基底からの引き戻しと高次消滅、零切断の近傍にわたる直極限への移送を証明しています。原文は [Ka, Theorems 4.3–4.4]、[KoT, §2, Proposition 2.3]、[Koi12, §§5–6] を挙げています。
