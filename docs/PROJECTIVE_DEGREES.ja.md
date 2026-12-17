# 射影直線の整数次数と商直線の Fubini–Study 計量

[第III章](CHAPTER_III.ja.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [English guide](CHAPTER_III.md)

ANNS v1.2 p.415 の III.2.25–26 と Appendix p.900 の式 (395) に対応する。入口は `ANNS.ChapterIII.ProjectiveDegrees`。以下では `ANNS.ChapterIII.ComplexGeometry` を開く。[利用例](../Examples/ProjectiveDegrees.lean) に整数次数、評価、曲率の例がある。

## 射影直線の符号

`LineDegree.remark_2_25` が三つの遷移関数、正則束の同型、積分値、整数係数での生成元をまとめる。座標は z = Z⁰/Z¹、w = 1/z であり、e_w = g_zw e_z と書く。

| 正則直線束 | g_zw | 第一 Chern 類の次数 |
|---|---|---|
| `LineDegree.taut` | z⁻¹ | −1 |
| `LineDegree.hyperplane` | z | 1 |
| `ProjectiveMetric.tangent` | −z² | 2 |

- `LineDegree.tangent_twist` は二つの開集合の一方で符号を変え、正則束として Tℙ¹ ≃ 𝒪(2) を示す。`tangent_twist_sheaf` は正則切断の層の同型。
- `LineDegree.H2` は II.3 の整数定数層の二次コホモロジー。`degree : H2 ≃+ ℤ` は、二つの半径 2 の円板の共通部分における連続な遷移関数の巻き数で計算する。II.3.86 と章末問題 II.2 を使い、すべての類がこの表示を持つことと、巻き数の一致が同じ類を表すための必要十分条件であることを証明した。
- `ProjectiveMetric.stokes` は分割の一を使ってコンパクトな台を持つ二つの項に分け、各々に mathlib の Haar 測度での部分積分を使う。座標変換のヤコビアンは反転の実行列式の絶対値と照合した。`integralDR` が実 de Rham 商上の積分である。
- `LineDegree.period` は整数係数を実係数に移し、III.2.22 と同じ比較同型の逆を使って、複素向きの面積係数を積分する。ここでの基本類による評価は、この de Rham 積分で表している。`period_degree` はすべての整数係数の類について巻き数との一致を与える。`integralCurvature_degree` は任意の正則直線束と任意の滑らかな Hermite 計量に使える。

## 商計量と正値性

`ProjectiveMetric.QuotientLine.mini_2_26` を参照。標準双対基底の座標で ℙ(V*) を表す。線形汎関数 a による超平面は ker a であり、評価写像が商から双対ファイバーへの同型 `fiberEquiv` を与える。各ピボットで標準基底ベクトルの類が正則フレームになることを `class_frame` で確認する。

`FubiniStudy.sq` は座標の絶対値の二乗和である。a(v) = c を満たす最小ノルム代表元は c ā / |a|²。`quotient_metric` はすべてのクラスについて二乗ノルムの最小値と滑らかな計量を比較する。ピボット座標を 1 に正規化するとフレームの長さの二乗は 1/(1+|z|²) になる。

`formula_395` は iΘ を実際の接続から計算する。成分表示は `FubiniStudy.fs_entry`、Hermite 形式は `fs_h`、下界は `lower_estimate`。任意の正則フレームと座標で正値性を使うには `QuotientLine.isPositive` を用いる。次元 0 でも非零ベクトルについての条件は成立する。`normalized_ddc` が (i/2π)Θ = ddᶜ log(1+|z|²) を示し、`line_normalization` が III.2.23(i) の形式との一致を与える。

[公理・依存検査](../Verification/ProjectiveDegreesAudit.lean) と [番号索引](CHAPTER_III_LOOKUP.md) を併用できる。
