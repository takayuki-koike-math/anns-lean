# III.2.114　Dolbeault–Grothendieck の補題

ANNS v1.2 p.468。入口は `import ANNS.ChapterIII.DolbeaultGrothendieck`。
[利用例](../Examples/DolbeaultGrothendieck.lean) と [依存検査](../Verification/DolbeaultGrothendieckAudit.lean)。

## 使い方

複素多様体のアトラス A と正則ベクトル束の表示 P を使う。開集合 U の点 x について `hx : x ∈ U` とすると、`P.lemma_2_114 hx` は x の小近傍 W と W ⊆ U、さらに U 上の閉じた (p,q+1) カレント g に対する W 上の ∂̄ 原始形式の存在を与える。滑らかな形式では `P.lemma_2_114_smooth hx` を用いる。どちらも最初に W を選べるため有限個の係数に共通の近傍を使える。次元が成分ごとに違う場合も含む。外部入力はない。

## 証明

1. 問題 II.1(i) の `CauchyOperator.kernel_dbar` を各座標に適用する。一変数の解作用素を平行移動してパラメータを残し、微分と連続性を証明した。
2. 各座標 i に関し小近傍からの直線上で横方向の微分が消える切断関数を作る。その積と解作用素の負の転置で分布の局所右逆 Sᵢ を定める。テスト関数の台を固定した各段階で連続性を証明し、I 章の極限位相の結果を適用した。滑らかな場合は切断後に解作用素を作用させる。
3. `LocalDolbeault.Eliminates.identity` は外積と縮約の反交換関係から一座標のホモトピー公式を出す。誤差項は d z̄ᵢ を含む成分を消す射影を含む。有限個の座標で反復すれば正の反正則次数では誤差が消える。座標領域での結論は `current_local_exact` と `smooth_local_exact`。
4. `P.CurrentForm U p q` は局所の分布係数が座標と枠の変換に整合する族である。試験形式に対する双対作用を用いて変換の合成則と制限写像を証明し、III.1 の式 (125) と正則行列による乗法の微分から `P.currentDbar` を定めた。小近傍の一つの枠で得た原始形式は `Display.assembleCurrent` で束に戻る。

本文にある Bochner–Martinelli 核や Koppelman 公式の一般論を入力としていない。

## 補題直後の完全性

* `LocalDolbeault.CR.holomorphic` は任意の座標開集合上でスカラー分布の ∂̄ の核と正則関数を同一視する。実座標への移行と体積の一致、楕円型主記号と転置、I.8.40 の `ANNS.EllipticLocal.regular_distribution` を用いた。分布の大域的な貼り合わせには I.8.19 のコンパクト集合上の 1 の分割と、固定台の各段階での連続性を使う。
* `P.embedForm` と `P.current_kernel_zero` は、開集合ごとの包含写像と、次数 0 における閉形式の全単射を与える。`P.currentSheaf` は複素ベクトル空間に値を取る層。`P.includeForms_d` は包含と ∂̄ の可換性。
* n 次元のアトラス `b : A.Pure n` と Hausdorff、σ コンパクトの仮定の下で、`HolBundle.Presentation.Dolbeault.resolutionA` と `resolutionK` は同じ次数 0 の核を分解する。`fineA` と `fineK` は各項の fine 性。滑らかな関数による作用を各項に入れ、微分には複素線形性を使う。比較の自然性には第 II 章の `LocalDeRham.Diagram.Morphism` を利用できる。
