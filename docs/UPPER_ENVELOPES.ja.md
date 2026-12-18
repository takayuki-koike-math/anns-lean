# III.2.86　上包絡の上半連続正則化

ANNS v1.2 pp.449–450。入口は `import ANNS.ChapterIII.UpperEnvelopes`。
[利用例](../Examples/UpperEnvelopes.lean) と [依存検査](../Verification/UpperEnvelopesAudit.lean)。

`ANNS.ChapterIII.Plurisubharmonic.Envelope` で `LocallyBounded U G` は各点の近傍に全添字共通の実上界を要求する。添字型には非空性を仮定し、可算性を要求しない。`supFamily G` が各点での上限、`envelope G` がその近傍フィルターに沿う limsup。値はともに `WithBot ℝ`。開近傍すべてを走る本文の式 `LocallyBounded.formula` では、大きな開近傍上の上限が +∞ となる可能性のため、等式の両辺を `WithTop (WithBot ℝ)` に入れる。

* `Envelope.proposition_2_86` は座標領域、`ComplexGeometry.Atlas.proposition_2_86` は任意の複素多様体上の主張。
* `ComplexGeometry.Atlas.least_envelope` は各関数以上であることと、多重劣調和な優関数の中で最小であることを合わせた形。
* `Envelope.moving_limit` は中心を縮小する閉球上で動かして最大値を取る。これは各円周上で元の上半連続関数へ単調減少する。III.2.80 で使った下側切断の円周平均の収束をそのまま適用できる。本文の逆 Fatou に相当する評価をこの方法で示し、平均の右辺や中心が −∞ となる場合も含めた。

追加の外部入力はない。
