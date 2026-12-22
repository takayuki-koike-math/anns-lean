# III.2.72　有限段階から非コンパクトな解消を作る

[English](STATIONARY.md) · [原文 442 頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=460) · [第III章](CHAPTER_III.ja.md) · [用例](../Examples/ResolutionStages.lean)

与えられた改変列から被約複素空間の解消を構成する判定条件です。[自然数順の解消塔への反例](RESOLUTION.ja.md)により、すべての被約複素空間にこの条件を適用することはできません。特異集合がコンパクトなら[有限解消](SAMUEL_COMPACT_RESOLUTION.ja.md)を直接使えます。

```lean
import ANNS.ChapterIII.StableStrategy

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary

#check resolved_of_strategy
#check resolved_iff_settles
#check resolved_iff_escape
#check Stages.Escapes.stabilizes
#check Stages.Stabilizes.tower
#check simple_of_compact_windows
```

## 適用の手順

1. [Stages](../ANNS/ChapterIII/StableStages.lean) で、元の被約複素空間の特異集合の上に滑らかな閉中心をとるブローアップ列を指定します。各段の写像が元の空間への写像と両立することが必要です。同型の段も許されます。途中で終わる場合は同型で補えます。
2. 特異集合に含まれる各コンパクト集合について [SettlesOn](../ANNS/ChapterIII/StableStep.lean) を示します。開近傍と一つの段階を選び、そこで特異集合の逆像が単純正規交差であることと、以後の各変更がその近傍の外に支えをもつことを示します。近傍と段階はコンパクト集合ごとに選べます。列は全てのコンパクト集合に共通です。
3. [resolved_iff_settles](../ANNS/ChapterIII/StablePersist.lean) の逆向きに適用すると [Parallel.Resolved](../ANNS/ChapterIII/ParallelResolve.lean) が得られます。これには正則部分上の双正則性、固有全射、単純正規交差と、相対コンパクトな開集合上で非自明な段階が有限個に限られることが含まれます。

## 極限の構成

各段の例外集合の像の族を局所有限に選び、固有写像定理で後続段の像の合併が解析的であることを示します。[StableImages](../ANNS/ChapterIII/StableImages.lean) から、ある段の開部分が以後の各段へ持ち上がるための共通の例外集合が得られます。

[StableWindow](../ANNS/ChapterIII/StableWindow.lean) と [LimitGluingLift](../ANNS/ChapterIII/LimitGluingLift.lean) は、有限段階の開部分を重なりで同一視し、局所環付き空間とその射を貼り合わせます。稠密な正則部分での一致と被約性が、持ち上げの一意性に使われます。[StableTower](../ANNS/ChapterIII/StableTower.lean) で全ての射影と変更列の条件を復元します。

単純正規交差を調べるとき、同じ大域的既約成分の二つの枝が一点で出会う場合に注意が必要です。[SimpleCompactWindows](../ANNS/ChapterIII/SimpleCompactWindows.lean) は、各点の関係する枝を一緒に捉えるコンパクト集合を用いて、単純性が極限にも引き継がれることを示します。

## 有限列を段階的に延長する場合

[用例](../Examples/ResolutionStages.lean)の三つ目は、無限列を先に選ばず、[Schedule.Strategy](../ANNS/ChapterIII/StableStrategy.lean) を与える方法です。コンパクト排尽を一つ決めます。各段階で許される状態と初期状態を指定し、許される状態から直前のコンパクト集合上を変えずに次の集合の近傍まで解消を延ばせることを示します。延長には有限個のブローアップを使い、次の状態も許されることが必要です。

`resolved_of_strategy` は有限列を順につなぎ、各コンパクト集合上で安定する列と解消を構成します。
