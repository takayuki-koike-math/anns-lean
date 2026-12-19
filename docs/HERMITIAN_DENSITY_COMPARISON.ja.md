# III.2.110　正則最高次数での二つの密度

ANNS v1.2 pp.462–463。入口は `import ANNS.ChapterIII.HermitianDensityComparison`。
[利用例](../Examples/HermitianDensityComparison.lean) と [依存検査](../Verification/HermitianDensityComparisonAudit.lean)。

二つの底計量を `g`、`g'` とし、束の計量 `h` を固定する。
`ComplexGeometry.HodgeVolume.Dominates g' g` は各点で二つの行列の差が半正定値という条件。
`ratio g g'` は行列式の比で、`change_volume` と `integral_change` が実際の体積測度と積分の変換を与える。

## 使う定理

以下の宣言は `ComplexGeometry.HolBundle.Presentation.Hodge` にある。
`changeFibre` は滑らかなコンパクト台付き形式の点での値を保ち、二つの計量で構成したファイバーの間を移す。

| 番号 | 宣言 | 仮定と結論 |
|---|---|---|
| III.2.110 前半 | `lemma_2_110_norm`、`formula_185` | 一般の正則ベクトル束で (n,q) 型のノルム密度が減少する |
| (185) の等号 | `formula_185_eq` | q = 0 では任意の二計量で等しい |
| III.2.110 後半 | `lemma_2_110`、`formula_186` | 正曲率の直線束では q ≥ 1 で逆曲率密度も減少する |
| (186) の等号 | `formula_186_eq` | q = 1 では計量の大小関係がなくても等しい |

## 二つの比較の違い

`Bidegree.FiberHodge.formula_185_expansion` は相対固有値の積を分母に持つ展開を与える。正則最高次数の因子が体積の行列式と相殺し、反正則側の q 個の積が残る。

逆作用素では二つの底計量だけを同時対角化する。この余標構で曲率行列 R は対角とは限らない。体積を含む内積の逆 Riesz 写像を `dualMap` とし、`line_dual` は曲率作用素とこの写像の合成を、反正則方向の内部積、次数 q−1 の逆 Riesz 写像、外積の順で表す。各係数に関する二次形式は R の半正定値性で非負になる。`energy_increases` と `variational_bound` から `inverse_comparison` が従う。q = 1 では次数 0 における相殺で `line_one_unchanged` が成立する。

原文が [De1, Lemma 3.2] から引用する比較も Lean 内で証明した。いずれの比較にも Kähler 条件・完備性は不要。
