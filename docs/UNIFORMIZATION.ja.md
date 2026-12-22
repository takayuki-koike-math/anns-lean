# III.2.176・178　Koebe の一意化定理と普遍被覆

ANNS v1.2 pp.515–517、III.2.176、III.2.178、式 (219)。[利用例](../Examples/Uniformization.lean) と [依存検査](../Verification/UniformizationAudit.lean) を参照してください。

```lean
import ANNS.ChapterIII.Uniformization

open ANNS.ChapterIII
#check Uniformization.theorem_2_176
#check Uniformization.open_uniformization
#check Uniformization.lemma_2_178_disk
```

## 使い方

| 条件 | 適用 | 結論 |
|---|---|---|
| Hausdorff、第二可算、単連結、`b : A.Pure 1` | `Uniformization.theorem_2_176 b` | 射影直線、複素平面、単位円板のいずれかと双正則 |
| さらに `hn : ¬CompactSpace X` | `Uniformization.open_uniformization b hn` | 平面か単位円板と双正則。この入口は第二可算性を Lindelöf 性に弱めても使えます |
| 底がコンパクトな Riemann 面、`hp : IsCoveringMap p`、被覆空間が単連結 | `Uniformization.lemma_2_178_disk b hp` | 種数が 1 より大きいことと普遍被覆が単位円板と双正則であることの同値 |

種数 0、1、標準束の次数については[コンパクトな場合の説明](CURVE_ELLIPTIC.ja.md)を参照してください。`CurveIndex.OpenUniformization A` は非コンパクトな場合を述べる命題で、`open_uniformization b` がその証明を返します。普遍被覆の Lindelöf 性は、底の一点を始点とする道を連続に持ち上げて終点を取る全射から得ます。

## 非コンパクトな場合の証明

ANNS の参照先は [Ab2, §§4–5]、[De4, VIII (11.12)–(11.13)] です。ここではポテンシャルを一つ構成して単射性を示す方法を使います。以下の `Surface` は計量と座標を選んだ曲面です。

1. [実 Dirichlet 空間](RIEMANN_MAPPING.ja.md)で、局所座標の逆数にカットオフを掛けた関数の Cauchy–Riemann 方程式の誤差を、コンパクト台をもつ実勾配の閉包への直交射影で補正します。`Source.corrector` が弱方程式を与えます。
2. III.2.114 の弱正則性を使う `Planar.weyl` で局所原始関数を得ます。重なり上の差は局所定数です。単連結性、定数層と特異コホモロジーの比較、II.3.79 の一次の単射性により差を取り除きます。`Surface.Dipole.exists_dipole` は一点に単純極をもち、他では正則な関数を与えます。
3. 円板上の Poincaré 不等式を連結性で任意のコンパクト集合に移します。`Dipole.relative` では補正の実部の勾配をコンパクト台の実関数の勾配で任意精度に近似し、指定したコンパクト集合の近くでは関数自体を一つの定数差まで一致させます。
4. 単射でなければ、互いに素な二つの開集合が一つの小円板を覆います。その中の非負な積型密度の積分を I > 0 とします。各因子の原始関数の一方を大きな円の外で切ると、外側に積分 −I の補正密度ができます。極近くの一枚にだけこの補正を入れます。
5. `Dipole.Fitting.lower_energy` は Stokes の積分が 0 であることと一枚ごとの変数変換から、近似誤差のエネルギーに下限 I + I − I = I を与えます。3 で誤差を I 未満に取れるので矛盾します。`Dipole.univalent` で極の外での単射性が従います。最後に省略値を使い、[平面領域の Riemann 写像定理](RIEMANN_MAPPING.ja.md)へ帰着します。

コンパクトな場合は種数 0 の完全線形系を使います。いずれの場合にも一意化定理、Green 関数の存在、特異点解消の入力は不要です。
