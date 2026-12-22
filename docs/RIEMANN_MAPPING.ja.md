# III.2.176　Riemann 写像定理と単連結曲面の Dirichlet 空間

ANNS v1.2 p.515、[Ab2, §§4–5]、[De4, VIII (11.12)–(11.13)]。入口は `import ANNS.ChapterIII.RiemannMapping`、名前空間は `ANNS.ChapterIII.Uniformization` です。[用例](../Examples/RiemannMapping.lean) と [依存検査](../Verification/RiemannMappingAudit.lean) があります。

## 平面領域から始める場合

* `riemann_mapping_at ho hs ht ha` は ℂ の開かつ単連結な真部分集合 U と a ∈ U を受け取り、U と単位円板の双正則同型を順逆の関数で返します。順方向は a を 0 に移します。点の指定が不要な場合は `riemann_mapping ho hs ht` を使います。
* 省略値から単葉な平方根を取り、有界な単射族を構成します。第二の点での絶対値を最大にする写像を Montel 型の部分列と単射性の極限で求めます。省略点があれば円板の自己同型と平方根によって絶対値をさらに増やせるため、この写像は全射です。逆の正則性には除去可能特異点定理を用います。

## 抽象的な Riemann 面から始める場合

* `plane_or_disk b h hi` は単連結な純一次元多様体について、平面への正則写像とその単射性から平面または単位円板との双正則同型を導きます。
* `Pole.classify` は非コンパクトな単連結曲面上、単純極を一つもち極以外で単射な有理型関数に適用します。極での関数値は任意です。`Pole.two_sheets` は単射性が失敗した場合に、同じ閉円板を像に含む互いに素な二つの単射近傍を与えます。
* `Surface.exists_surface` で既存の Hermite 計量と可算座標被覆を選びます。勾配の局所表示は uₓ − i uᵧ です。選んだ座標の体積密度の平方根で割ると、勾配の長さと二つの勾配の積分ペアリングが座標の選択によらなくなります。
* `Surface.project` は実 Hilbert 空間とみた複素 L² で、コンパクト台をもつ実試験関数の勾配の閉包への直交射影を返します。`Surface.approximate` が近似列、`Surface.closed` が弱い意味での閉性を与えます。`Surface.stokes` では一方の関数の滑らかさを他方の試験関数の台上だけで要求します。

[コンパクトな場合](CURVE_ELLIPTIC.ja.md) は種数 0 の完全線形系で証明済みです。非コンパクトな場合の単射関数の構成も、[一意化定理](UNIFORMIZATION.ja.md) で証明しました。`Uniformization.theorem_2_176` は両方を併せた入口です。
