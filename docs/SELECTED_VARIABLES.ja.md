# 球面積分と正則関数の完備化

ANNS v1.2 pp.359–362 と pp.377–380 の対応をまとめます。[索引](CHAPTER_III_LOOKUP.md)では III.1.24、III.1.27、III.1.28 を参照してください。まとめて使う場合は下記を読み込みます。

```lean
import ANNS.ChapterIII.SelectedVariables

open ANNS.ChapterIII.Hardy Set Metric
```

[実行できる例](../Examples/SelectedVariables.lean)には、二変数での一意性、三変数での乗算、円板での左逆と次数ゼロの場合などがあります。

## 記法と範囲

- 基底変数の空間 `E` は有限次元複素ノルム空間です。原文の場合は `Fin d → ℂ` を使えます。開集合 `U` には `[CompactSpace ↥(closure U)]` を置きます。連結性は使用しません。
- `W ι` は `EuclideanSpace ℂ ι`、`S ι` はその単位球面です。原文の m は `Fintype.card ι` です。正次元を使う箇所で `[Nonempty ι]` を指定します。一変数では `ι = Unit` として、線形等長同型 `line : ℂ ≃ₗᵢ[ℂ] W Unit` で移ります。
- `RegularOn K r f` は `K ×ˢ closedBall 0 r` の各点の近傍で `f` が正則という条件です。通常は `K = closure U` とします。Lean の全域関数表示のため、外側での値には条件を付けません。
- `A K ι hr` はこうした関数の球面境界値をパラメータごとにまとめた連続写像の部分空間です。`hr : 0 < r` が半径を指定します。内部での一致と境界値の一致の両向きが `ofAnalytic_ext` と `ofAnalytic_unique` です。これにより領域の外の値には依存しません。完備化が `X K ι hr` です。
- 球面の測度は mathlib の `volume.toSphere` を用い、半径 r の面積分は単位球面上で変数を r 倍し `r^(2*m-1)` を掛けて定めます。`energy r f` が二乗積分、`sphereArea_eq` が全測度の確認です。`traceL` にこの重みの平方根を入れるので、半径ごとの境界値を同じ L² 空間内で扱えます。

## 式と証明

| 原文 | 宣言 | 検証した内容 |
|---|---|---|
| (113) | `formula_113`, `norm_unitary` | 開集合上の上限が閉包での連続写像のノルムと一致し、ユニタリ変換で不変 |
| (114) | `formula_114`, `trace_expansion` | 球面上の無限級数と各次数の二乗積分の和 |
| (115) | `formula_115` | 単項式の直交性と階乗を含む積分値。ユニタリ不変性から線形形式のモーメントを求め、多項式の係数を比較 |
| (116) | `formula_116`, `block_coefficients` | 斉次成分の積分と形式多重線形級数の対角評価 |
| (117) | `formula_117_sup` | 任意の有限次数集合に対する射影と補射影の上限ノルム。原文は `Finset.range N` |
| (118) | `formula_118_sup`, `multiply_function` | 乗数の内部での上限による作用素評価。完備化上でも点ごとの乗算と一致 |
| (119) | `remark_1_24`, `projection_bounds`, `formula_119` | 円板での係数平方和の係数は 2πr。Taylor 剰余の除法はノルムが r の N 乗の逆数以下 |
| (130) | `evalBoundSq_eq`, `formula_130`, `function_bound` | Cauchy–Schwarz による点評価の定数と完備化への延長 |
| pp.377–378 | `remark_1_27`, `coefficient_function` | 内部での正則関数表示と単射性。小さい閉球上の一様極限と境界値の係数を照合 |
| pp.378–379 | `decomposition_X`, `function_PX`, `function_QX`, `polynomial_of_QX_eq_zero` | 切り詰め、除法、乗算とその恒等式。核は正則係数の次数 N 未満の多項式で表せる |
| pp.379–380 | `division_X`, `division_on_cylinder` | 正規化した除数 w^N − b について、固定した領域と小ささの仮定のもとで商と剰余を構成。反復の収束と商のノルム評価も含む |

## 何を引用しているか

正則な境界値の族は Oka の `Oka.Cauchy.Families.lift` と mathlib の連続線形写像を使って構成します。円板の差商については `Oka.Preparation.analyticOnNhd_ySlope_inner`、`finite_taylor_identity` と mathlib の `HasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope` を照合します。縮小写像は第I章の I.3.8 を使います。[公理検査](../Verification/SelectedVariablesAudit.lean)で、円柱上の除法が実際に I.3.8 と式 (118)、(119) を通ることも調べます。

`division_X` の一意性は同じ完備化内の一意性です。`division_on_cylinder` は正規化済みの除数に対し、摂動の絶対値が `r^N * κ` 以下で `κ < 1` となる領域を引数に取ります。原文の芽としての存在と一意性には [局所代数](LOCAL_ALGEBRA.ja.md) の `Weierstrass.theorem_1_28` を使えます。こちらには領域や小ささの引数がありません。二つの証明は独立に利用できます。
