# III.2.88　Fornæss–Narasimhan の円板判定

ANNS v1.2 p.450、[FN] と [GPR, Chap. V, Thm. 1.5]。入口は `import ANNS.ChapterIII.FornaessNarasimhan`、名前空間は `ANNS.ChapterIII.DiskExtension` です。[最小例](../Examples/FornaessNarasimhan.lean) と [依存検査](../Verification/FornaessNarasimhanAudit.lean) を用意しました。

* `theorem_2_88 h hu` は複素空間であることと ℝ∪{−∞} 値関数の上半連続性を受け取り、多重劣調和性とすべての正則単位円板への引き戻しの劣調和性が同値であることを返します。`disks_iff h` では上半連続性も右辺に含めます。特異点や非被約構造があっても適用できます。
* `singular_disk_input` は従来の `AnalyticGeometry.Potentials.SingularDiskInput` 自体の証明です。従来の引数付き定理を使う場合にも渡せます。`quotient` で整合的な定義イデアルの閉部分空間を扱い、既存の III.2.87 と被約化の比較に接続しました。
* 局所延長の中核は `local_extension` です。局所射影の総枚数に関する帰納法で比較原理を証明し、連続多重劣調和関数による補間を経て、一つの閉球上での減少列を構成します。切り詰めを用いて値 −∞ も扱い、得られた延長が解析集合上で元の芽と一致することを示しています。
* 第173～179分冊の証明を統合しました。円板判定と特異点の解消を外部入力としません。
