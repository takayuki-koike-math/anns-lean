# III.2.131　実第一 Chern 類によるユニタリ平坦性の判定

ANNS v1.2 p.478、[Koi13, §2.3, Proposition 2.4]。入口は `import ANNS.ChapterIII.FlatLineCriterion`。
[利用例](../Examples/FlatLineCriterion.lean) と [依存検査](../Verification/FlatLineCriterionAudit.lean)。

`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.Flatness` の `proposition_2_131 L dd` は、
第二可算 Hausdorff 複素多様体上の正則直線束 `L : Object A 1` について
`HasFlatStructure L ↔ realFirst L = 0` を与える。全体に共通の次元を指定する必要はない。
`realFirst` は III.2.22 の `realC1`。局所コンパクト性をアトラスから得てパラコンパクト性を推論している。`original` で直接 `realC1` を使える。

* 仮定 `dd : DoubleLemma A` は滑らかな d 完全 (1,1) 形式が ∂∂̄f と書けるという原文の条件。`compact_kahler g L hg` は純次元のコンパクト Kähler 多様体で III.2.125 から、`first_vanishing L hv` は H¹(X,𝒪)=0 のもとで III.2.118 からこの条件を証明する。
* 平坦性は III.2.123 の層の局所枠が存在すること。元の表示を固定しない。順方向は `ChernInvariance.move` で同型に沿って各局所基底を移し、遷移単元と II.3.86 の類が保存されることを使う。平坦計量の曲率の消滅を III.2.22 に渡す。
* 逆方向では III.2.22 の実コホモロジー類を実 de Rham 複体まで戻し、恒等写像による引戻しでスカラー形式に移す。実 1 形式の二成分が `Exact` の原始形式を与える。実数値ポテンシャルは共役平均で得る。
* 補正後の重み φ − 2πf の ∂∂̄ が消えることから III.2.77 で局所的に Re u と書き、基底を exp(u/2) 倍する。新しい枠で元の計量の重みが 2πf に揃い、遷移の絶対値が 1 となる。逆数と共役の一致から局所定数性を導き、構造層の行列に戻す。
* 最後の用例は III.2.130 まで戻って H¹(X,U(1)ₓ) の元の一意性を示す。

新規外部入力なし。コンパクト Kähler 系の証明に使う有限次元性は III.2.120 の既存の経路を通る。
