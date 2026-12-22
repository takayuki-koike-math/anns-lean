# III.2.57・式 (164) を III.2.71 から使う

[現在の主定理](GRADIENT_WITHOUT_RESOLUTION.ja.md) は任意次元で主化の入力を必要としません。この文書では III.2.71 からの別導出を扱います。

ANNS v1.2 p.432、pp.441–442。入口は `import ANNS.ChapterIII.GradientFromResolution`。
[利用例](../Examples/GradientFromResolution.lean) と [依存検査](../Verification/GradientFromResolutionAudit.lean)。
以下では `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge` を省略する。

`theorem_2_57` は実ユークリッド空間上で原文の開近傍、正の定数、0 と 1 の間の指数を返す。
`gradient_inequality` は有限次元実ノルム空間向け。
いずれも [III.2.71](LOG_RESOLUTIONS.ja.md) の引数 `PrincipalizationInput` に、`import ANNS.ChapterIII.MarkedPrincipalizationInput` で使える `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.principalization_input` を渡せます。[用例](../Examples/LocalHypersurfaces.lean)では `GradientBridge.principal_resolution Marked.principalization_input n` で任意の n に対して `ANNS.ChapterIII.Gradient.PrincipalResolution n` を得ています。

1. `principal_resolution` で零点のまわりの連結な球に正則関数を制限する。零関数の芽は既存の `Gradient.holomorphic` が処理する。ほかの場合、関数 1 個が生成するイデアルは連接で成分上恒等的に零ではない。
2. 球の中の一点集合に局所主化を適用する。`resolved_at` は開制限を周囲のベクトル空間の開集合に移し、固有性と全射性を保持する。
3. `pulled_zeros` と `section_form` は引き戻した切断の零点集合と正規交叉の座標を照合する。芽での同伴関係から、開近傍で元の関数そのものを正則な単元と単項式の積として書く。座標の中心は原点に移し、現れない変数の指数は 0 とする。
4. こうして得た `Gradient.PrincipalResolution` を [勾配不等式の既存の証明](REAL_ANALYTIC_TOOLS.ja.md) に渡す。実次元 1 以下や非臨界点ではこの存在入力も不要。

[Lo2] は本文の出典。[BM1, Remark 1.8, Theorem 1.10] の局所構成から上の特殊化までは Lean で証明した。恒等写像との貼り合わせ、抽象空間の特異点解消、Stein 空間の定理 B はこの接続では使わない。
