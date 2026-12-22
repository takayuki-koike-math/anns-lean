# 可算 Leray 被覆と Dolbeault の自然位相

`import ANNS.ChapterIII.CountableLerayTopology`。最小の使用例は [Examples/CountableLerayTopology.lean](../Examples/CountableLerayTopology.lean) にあります。

## 式 (218)

非被約を許す複素空間、連接層 M、可算 Leray 被覆 U を取ります。II.3.61 の群に定める位相は `ComplexGeometry.AnalyticGeometry.CoherentCech.intrinsic` です。`formula_218` は Čech コサイクルからこの群への実際の写像が商写像であると述べます。零の閉包でさらに割る操作は行いません。

* `SectionTopology.Cech.refineEquiv` は細分写像による連続線形同型です。逆写像の連続性には、コサイクルと一つ前のコチェインの直積からの全射への開写像定理を使います。
* `independent` は任意の二つの可算 Leray 被覆の共通 Stein 細分を可算に取り、位相の一致を導きます。細分先の Leray 性は III.2.165 によります。
* `intrinsic_finite` は有限次元なら通常の複素ベクトル空間の位相と一致することを示します。一般の場合に有限次元性は不要です。

## 注意 III.2.161

以下の宣言は `ComplexGeometry.DolbeaultTopology` 内です。`remark_2_161` は、同じ II.3.61 上で Čech 商位相と III.2.116 により移した滑らかな Dolbeault 商位相が等しいと述べます。`functions` は 𝒪(E)、`omega` は Ωᵖ(E) に使えます。X は純次元の複素多様体、E は有限階数の正則束で、コンパクト性・像の閉性は仮定しません。

* `toDolbeault` は可算 Leray 被覆の Čech 商から III.2.115 の位相をもつ Dolbeault 群への連続線形同型です。`toDolbeault_class` は II.3.79 と III.2.116 の比較写像でその像を特定します。
* `hausdorff_iff`、`closed_range_iff`、`not_finite_of_nonhausdorff` は同時 Hausdorff 性、正次数での閉像性との同値、非 Hausdorff の場合の無限次元性を与えます。

## 比較の証明

原文 pp.512–513 の二重複体を用い、途中の選択の連続性を仮定せずに比較します。II.3.65 と II.3.79 から各行の正次数の完全性を導き、A.1.5 の連立方程式を満たす代表元を取ります。一度可算な細分に移り、各交わりの閉包を元の交わりの中に収めます。滑らかな形式の層の軟性により、全ての補助切断を大域切断で表示できます。この細分の Leray 性は不要です。

方程式が定める解空間は、全てのチャートでの点評価を用いると Fréchet 空間の可算積の閉線形部分空間になります。`ladder_compare` は符号 (−1)^(q(q+1)/2) を含む代表元の同一視です。次数 0 は貼り合わせと導来関手の自然写像を使います。二つの射影のうち一方が境界を法として全射になるので、境界を与える一つ前の空間を付け加えて開写像定理を適用します。双対や閉値域の定理を新たな入力にはしていません。

台付き形式とカレントについては原文でも [Lau, §2] の別の議論を要します。この結果が扱うのは通常の滑らかな形式で、III.2.132 の非コンパクトの場合の残りとは区別しています。
