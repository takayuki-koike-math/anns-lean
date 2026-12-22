# III.2.72　対数的解消の貼り合わせと狭義変換の非特異化

[III.2.72 の適用範囲](RESOLUTION.ja.md) · [仮定と検証](ASSUMPTIONS.ja.md#desingularization-tower)

```lean
import ANNS.ChapterIII.LocalResolutionSNC
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
#check Compatible.log_singular
#check LogModification.formula
#check factored_any_iff
#check extend_local
#check strict_compact
#check Split.prepare_all
#check Split.complete
#check SingleOff.factorization
#check SingleOff.smoothing
```

ANNS v1.2 p.442、式 (168)。[同一の固有改変の局所有限分解](LOCAL_RESOLUTION_FACTORS.ja.md) の枠組みを使います。

* [対数的解消](../ANNS/ChapterIII/LocalBlowGlobal.lean) の貼り合わせには、被約複素空間を覆う有向な開被覆と、各部分での **両立する** 最終射を与えます。特異集合のイデアルを主化した各部分の対数的解消から大域的な主化、非特異化と全逆像の単純正規交差性を得ます。式 (168) の有効 Cartier 因子は一意です。
* [分解条件の同値](../ANNS/ChapterIII/LocalBlowAny.lean) は底空間に特異点を許し、指定集合の外が滑らかという仮定も不要です。[延長](../ANNS/ChapterIII/LocalBlowAcross.lean) では改変の台を含む開部分での局所有限分解を、外で恒等写像にして保ちます。
* [狭義変換](../ANNS/ChapterIII/LocalBlowCompact.lean) を滑らかにする操作では、周囲の空間に特異点を許し、解析的部分集合での有限列を周囲に持ち上げます。[分離した開部分](../ANNS/ChapterIII/LocalBlowSplit.lean) では、例外部分 W を覆う可算個の互いに交わらない開部分を選び、各部分と W の共通部分がコンパクトであれば、必要な長さが非有界でも一つの改変にできます。
* [三つの操作への分解](../ANNS/ChapterIII/LocalBlowThree.lean) は Z の W の外での滑らかさと、そこで Z に沿う一度のブローアップで滑らかになる条件 `SingleOff` を用います。最初に Z の狭義変換を滑らかにして、そこを中心とする一段を挟み、W の上に残る特異点を処理します。最後の結論は非特異化です。単純正規交差性まで得る最初の項目とは仮定と結論が異なります。

各定理の適用には、両立する局所解消の選択や `Split`、`SingleOff` など、上で述べた条件の確認が必要です。[利用例](../Examples/LocalResolutionSNC.lean) と [依存検査](../Verification/LocalResolutionSNCAudit.lean) を収録。
