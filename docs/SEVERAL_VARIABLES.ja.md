# 多変数の正則関数、流と双正則写像

ANNS v1.2 の pp.362–375 で、定理番号が独立に付いていない記述に対応します。`III.1.(120)` などは原文の式番号、`III.1.P363` などは本文の開始ページを表す索引用のキーです。まとめて使う場合は `import ANNS.ChapterIII.SeveralVariables` を指定します。個別に引用する場合は [索引](CHAPTER_III_SUPPLEMENT.md) の該当モジュールだけを読み込めます。

## 解析に使う入口

| 参照 | `ANNS.ChapterIII` 以下の宣言 | 仮定と結論 |
|---|---|---|
| pp.362–363 | `Polydisc.cauchy_derivatives` | 閉多重円板上の各点で解析的。内部の任意の点で多重指数の偏微分が正向きの反復円周積分と一致 |
| (120) | `Polydisc.formula_120` | 半径は各成分で正。中心で各半径、各階乗、閉多重円板上の上限を保った評価 |
| p.363 | `Polydisc.weierstrass` | 正則関数列の局所一様極限と、全ての多重指数の偏微分の局所一様収束 |
| p.363 | `Holomorphic.montel_sequence` | 各コンパクト集合で一様有界なら一つの部分列が全ての多重指数に同時に使える |
| p.365 | `Holomorphic.kerDbarEquiv` | `SmoothFunctions.Space` 上の連続な ∂̄ の核とコンパクト収束の位相を持つ正則関数空間の連続線形同型 |
| (121)・(122) | `Jacobian.formula_121`、`formula_122` | 実微分可能な写像の合成。共役成分の寄与を含む |
| (123) | `Flow.formula_123` | 滑らかな実時間局所流、成分ごとの微分方程式、各時刻の正則性と逆写像 |
| pp.369–370 | `Biholomorphic.inverse_theorem`、`Implicit.implicit_theorem` | 正則な局所逆写像、直積近傍の零点集合全体のグラフ表示と一意性 |
| (124) | `Jacobian.formula_124` | スカラー制限と体ノルムによる行列式の比較 |
| pp.371–375 | `Biholomorphic.dimension`、`pullEquiv`、`pushed_analytic` | 非空開集合の次元、関数環の位相つき同型、正則ベクトル場の押し出し |

`ComplexTangent.H n` は `Fin n → ℂ` です。反復積分の正規化定数は各積分に分けました。座標の昇順を標準とし、`Polydisc.mixed_perm` が順序からの独立性を、`partial_eq` が実微分から作る Wirtinger 記法との一致を保証します。次元 0 では積分は空の反復です。

## 証明の依存関係

- 極限と一次微分の交換に `Oka.Preparation.holomorphic_locally_uniform_limit_fderiv`、スカラー値の解析性に `Oka.Cauchy.analyticOnNhd_of_differentiableOn` を使います。一次微分の定理を座標ごとに反復し、多重指数に拡張します。
- 正則関数の環は `Holomorphic.compactAlgebra` として実際の連続関数空間の閉部分代数で実現します。`toHol` により構造層の切断で用いる `Hol` と同じ関数を得ます。可算個の半ノルムの比較は任意の連続関数の線形部分空間に適用できます。
- `∂̄` は標準枠に沿った滑らかな係数の組を返します。台を指定しない関数には第I章と同じ零延長を用い、境界に正則性を課しません。第I章の閉グラフ定理・開写像定理から二つの位相を比較し、I.6.41 の Montel 性を閉部分空間に移します。空集合の関数環も含みます。
- `Flow.mixed_deriv` が時間と初期値の微分交換を与えます。`Flow.variation_B` は原文の行列の各列に適用できる変分方程式です。元の軌道と変分を対にした自律系で第I章の解の一意性を適用し、反正則方向の微分が消えることを証明します。
- `Oka.Stein.inverse_germ` の左逆と mathlib の `HasStrictFDerivAt.map_nhds_eq_of_surj` から両側の逆を得て、開近傍に縮めます。この同じ定理を三角形の写像にも適用します。双正則な開集合の次元の一致は接空間の線形同型で直接証明しています。

[利用例](../Examples/SeveralVariables.lean) には零次元、多重円板の評価、Montel、核、局所流、陰関数、次元と向きの例があります。[依存検査](../Verification/SeveralVariablesAudit.lean) では証明本体までたどって上の依存関係を確認できます。式 (125)–(128) に関する形式・カレント・Levi 形式の座標変換は[座標不変性](COORDINATE_INVARIANCE.ja.md)を参照してください。
