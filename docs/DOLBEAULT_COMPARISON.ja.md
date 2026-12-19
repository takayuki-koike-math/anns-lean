# III.2.115–116　Dolbeault コホモロジーと比較同型

ANNS v1.2 pp.468–469。入口は `import ANNS.ChapterIII.DolbeaultComparison`。
[用例](../Examples/DolbeaultComparison.lean) と [依存検査](../Verification/DolbeaultComparisonAudit.lean)。

## 数学的な対象

名前空間は `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault`。アトラス A に対する正則ベクトル束 E の表示を P とする。通常の `Dol P p q`、カレントの `DolK P p q` は実際の ∂̄ の核を直前の像で割ったもの。次数 0 の分母は 0。自明な直線束では `scalar` を用いる。

純次元を表す `b : A.Pure n`、Hausdorff 性と σ コンパクト性のもとで `Dolc P b p q` と `DolKc P b p q` を構成した。`compactA_iff`、`compactK_iff` はあるコンパクト集合の外での制限が零になるという条件。`asTest_d` は III.2.107 のテスト形式と ∂̄ の一致。次数 0 の `omegaZero` と `omegaZeroC` は III.2.14 の Ωᵖ(E) の正則切断、コンパクト台付き正則切断との同型である。

## 位相

`Presentation.FormTopology` の `Cover` は可算個の座標と局所枠の組による被覆。σ コンパクトなら `canonical P` で一つ取れる。式 (93) で各座標の成分を読み、I.6.41 の全導関数のコンパクト収束位相で積を取る。貼り合わせ条件は閉じており、`Cover.frechet` はこの位相で滑らかな形式の空間の完備性、可算近傍基、Hausdorff 性、局所凸性を与える。`Cover.changeCover` は同じ形式を保存する連続線型同型である。

コンパクト台付きでは台を固定した閉部分空間をコンパクト増大列に沿って取り、局所凸空間の帰納極限位相を入れる。各段階が閉埋め込みになること、I.6 の strict LF 空間の定理による完備性と有界集合の特徴付けを含む。`differential` と `differentialC` は連続である。

核に部分空間位相、コホモロジーに商位相を入れた。`topDol` と `topDolC` に対応する位相は `topo` と `topoC` で元の商に移せる。`topo_eq` と `topoC_eq` により被覆とコンパクト増大列に依存しない。正次数では Hausdorff 性と直前の像の閉性が同値。像の閉包は取らない。

## III.2.116

`dolbeaultIso`、`dolbeaultIsoC`、`currentIso`、`currentIsoC` は Ωᵖ(E) の正則切断の層の複素ベクトル空間としてのコホモロジーに値を取る。III.2.114 の二つの fine 分解を II.3.65・73 の比較に渡し、次数 0 の核を任意の開集合上で同定した。`theorem_2_116` は両方の包含が全単射で比較の三角形が可換になることを述べる。`current_class` と `current_classC` は代表元の式、`forget_omega` は台を忘れる写像との可換性である。

この比較は複素線型同型。III.2.115 で構成した位相と層コホモロジーの別の位相が一致するという仮定は置いていない。新規外部入力なし。
