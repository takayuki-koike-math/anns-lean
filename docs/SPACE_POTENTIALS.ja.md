# III.2.87　複素空間上の多重劣調和性

ANNS v1.2 pp.450–451。入口は `import ANNS.ChapterIII.ComplexSpacePotentials`。
[利用例](../Examples/ComplexSpacePotentials.lean) と [依存検査](../Verification/ComplexSpacePotentialsAudit.lean)。

* `ComplexGeometry.AnalyticGeometry.Potentials` の `base h` はもとの点集合上で被約化の切断を評価する。もとの構造層を使う別の構成には変更を加えない。`definition_2_87` はこの定式化と、被約化の各点で開集合内の閉解析的部分集合としての埋め込みを使う原文の定式化を結ぶ。`definition_2_87_strict`、`definition_2_87_real`、`definition_2_87_joint` も同様。
* `Plurisubharmonic.Space.Patch` は Oka の `Stein.Presentation` を含む。位相的な埋め込みに加え、像の解析性、正則関数の引き戻し、局所的な周囲への延長を要求する。`Patch.window` では `Oka.Stein.locallyClosed` により近傍を縮め、閉性を確保する。
* `embedding_independence` は任意の局所埋め込みへの変更。`Patch.lift_map` を双方向に使い、各成分の正則な持ち上げを得る。狭義の場合は引き戻しに ‖z − G(F(z))‖² を加える。これは埋め込まれた空間上で消え、微分 dF が消す非零方向で正の Levi 形式を与える。`strict_joint_any` は同じ延長が狭義かつ Cᵏ となることまで保つ。
* `pull_psh` は非被約空間も含む局所環付き空間の射を受け取る。III.2.83 を用い、III.2.88 には依存しない。`reduction_global` は被約化上で III.2.87 を再度適用してよいことを示す。
* `manifold_psh`、`manifold_strict` は III.2.80・85 と一致することを示す。`manifold_Ck_psh` と `manifold_Ck_strict` は開集合上の同時条件をそれぞれ二つの条件の連言と同一視する。特定のアトラスを指定する場合は `ComplexGeometry.Atlas.space_psh` などを使う。

追加の外部入力はない。本文で [Gr3] と [GPR] が参照される埋め込みの独立性を証明した。[Ri] の局所連続延長と閉部分空間全体からの近傍延長は別の主張で、この証明には使っていない。
